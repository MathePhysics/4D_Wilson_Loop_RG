# (H1) for the four-dimensional Wilson net

**Review of 2 January 2027.** The argument for [a prescribed state](#av-selected) uses [the spatial averages of the microscopic row](#av-frame). The [induction on annuli](#est-av) completes all intermediate spatial resolutions. It uses [the likelihood at a restart](#lem-start-av) and [the connected graph at the two observed resolutions](#av-terminal) at the small end, and [the complete face estimate](#lem-filled-transfer) on larger annuli. The [passage to the multiplier algebra](#lem-averages) uses the raw observations in the proof of [`lem-germ`](#lem-germ). The selected proof includes the entropy comparison (AV20)–(AV21) and [the size of the measurement region](#av-large-measure).

In particular this argument does not use (V27) of the sphere note. The obstruction to the proposed coercive estimate is given after (AV6). The earlier formulations in terms of the reached field with missing columns and the proof for almost every component are retained below for comparison. The claims about their status in earlier sections refer to those routes.

The [standalone manuscript](../YM4_Factoriality.tex) contains the complete argument in Sections 4–14, including the joint measurements of Sections 12–14. The remaining discussions of the [older handover](../../rotation/README.md#handover-1-january-2027) and [whole-sphere approach](#lem-whole-swap) are retained as history.

The [direct argument in the tube](#the-direct-argument-in-the-tube)
uses the [averaged induction](#lem-averaged-rings). The
[middle-interval construction](#lem-middle-fill) separates the large
rings into a bounded window with missing columns and a recursion for
the filled layer. The [face construction](#lem-face-history) keeps
track of successive changes of thickness in that recursion.
The [filled-interval argument](#lem-filled-transfer) and
[cover of a partially observed layer](#lem-round-masks) use the
earlier Wilson comparisons. [Recovery of central periods](#lem-mask-centre)
applies only to loops in the enlarged observed region. The comparison
between two endpoints that can each cross the missing part is open.
The [local reverse kernels](#lem-graded-local-law) and [stationary noise
identity](#lem-increment-sum) give a comparison through the retained
history. The new argument for [integrating out the free links](#lem-pinned-crossing)
uses the conditional Poisson equation. [Formula (PF9)](#lem-pf-transfer)
concerns prescribed smooth directions. The [new argument through
(AH)](#lem-angular-schur) proposes simultaneous control of all
rotations supported in one square of a flat array, after integration
of the free links. [The inverse estimate (AP)](#lem-angular-probe)
improves the power for prescribed spatial averages. For the fixed
packet question see [the sum over disclosures](#lem-packet-scales)
and [the single omitted interval](#lem-fixed-sides). These arguments
need independent checking. The [open steps](#open-rings)
include propagation across the ring with its endpoint records retained.
The final passage uses `lem-comm` and `lem-germ` with the loop class specified
in `q-loops`. See also [the sphere note](YM4_Sphere_Localisation.md).

*References.* Every statement has a fixed label, such as `thm-main`, which is also its link target.
Cite the label.

## Status

| Label | Content | Status |
|---|---|---|
| [`lem-averaged-rings`](#lem-averaged-rings) | likelihood estimate for one or two arms and summation over cells | finite-chain proof using the local Wilson shell comparison |
| [`lem-packet-scales`](#lem-packet-scales), [`lem-fixed-sides`](#lem-fixed-sides) | fixed packets, (FP)–(FP4) | uses the unconditioned Wilson shell bound and the path count, leaves the contribution involving all scales open |
| [`lem-central-packet`](#lem-central-packet) | central projections, gauge-invariant predictors and one omitted interval | (CP1)–(CP5) use the stated joint representation inputs, no collective cancellation yet |
| [`lem-predictor-swap`](#lem-predictor-swap), [`lem-whole-swap`](#lem-whole-swap) | actual predictor differences and one binary reading on every wall around the sphere | (PS1)–(WS6) give necessary consequences of a surviving residual, no contradiction yet |
| [`lem-middle-fill`](#lem-middle-fill) | propagation to all larger rings with fixed microscopic thickness | conditional on the bounded window and the filled intervals |
| [`lem-two-inputs`](#lem-two-inputs), [`lem-start`](#lem-start) | input 1 for a mask and the start at the scale of the gap | open at the chart, measured frames and constrained reference |
| [`lem-face-history`](#lem-face-history) | prefix geometry, cell count and conditioning order for filled intervals | uses signed distances, Wilson comparisons still required |
| [`lem-filled-transfer`](#lem-filled-transfer) | propagation on a fully observed time layer | proposed proof using the reached and bare graph comparisons, needs review |
| [`lem-round-masks`](#lem-round-masks), [`lem-mask-centre`](#lem-mask-centre) | cost of a thin enlargement and central periods on the cover | uses the filled comparison and the full-group spatial proxy, needs review |
| [`lem-sampler-cut`](#lem-sampler-cut), [`lem-centre-record`](#lem-centre-record) | local reverse variables and their microscopic covers | uses the averaged local exchange and simply connected covers |
| [`lem-whole-collar`](#lem-whole-collar) | comparison with all reached inputs of the observed region retained | conditional on cell counts and the bulk estimate |
| [`lem-reached-joint`](#lem-reached-joint), [`lem-hs`](#lem-hs) | comparison of the full reached graph and summation over modes | uses the Wilson score identities and a connected held graph |
| [`lem-flat-transfer`](#lem-flat-transfer), [`lem-edge-transfer`](#lem-edge-transfer), [`lem-bare-rings`](#lem-bare-rings) | flat layer and one straight edge | restricted geometries |
| [`lem-disconnected`](#lem-disconnected) | two components joined by paths at both ends | obstruction to conditional factorisation on the polynomial chart |
| [`lem-beyond-mass`](#lem-beyond-mass) | rings beyond the proposed rotation length | **open**, see [`open-rings`](#open-rings) |
| [`est-graded`](#est-graded) | joint comparison on a graded mesh | **open** |
| [`lem-layers`](#lem-layers) | normalised integrals and cutoffs | one-integral bound (LS) on a common extended chart |
| [`est-gap`](#est-gap) | rotation and mixed second derivatives | exact identity (GW) and local bounds, transfer to the joint density open |
| [`lem-frame-window`](#lem-frame-window) | concentration of the transported adjoint frames | on patches covered by the spatial bridge |
| [`lem-thick`](#lem-thick) | geometry of partial observations | endpoint reassignment proved, uniform geometry open |
| [`lem-averages`](#lem-averages), [`lem-pinned-data`](#lem-pinned-data) | `q-global` and `est-av` imply (H1''). No tube occurs in `est-av` | proved with these inputs |
| [`est-av`](#est-av) | masked comparison given averages of the row, exponent above $\frac32$ | argument written out, with the start [`lem-start-av`](#lem-start-av). It uses (V25)–(V29) of the sphere note. Not checked by anyone else |
| [`lem-tube`](#lem-tube) | `est-R` and the single-path bound imply (H1'') for the periodic law | conditional on the inputs of [`lem-count`](#lem-count) |
| [`lem-ring`](#lem-ring) | integrated density bound implies `est-R` | conditional on the hypotheses of `lem-density` |
| [`prop-rings`](#prop-rings) | two-surface induction for the integrated excess | conditional proof, Wilson inputs in [`open-rings`](#open-rings) |
| [`est-near`](#est-near) | the links next to the known row are regular, given the data and a regular outside | **open** |
| [`lem-likely`](#lem-likely) | bounds for the action with the row held; the large-field part of `est-near`, up to a decay on one scale | proved |
| [`lem-price`](#lem-price) | price of irregular links given the coarser field, same threshold on both levels; without the row | proof written out, not checked by anyone else |
| [`lem-boundary`](#lem-boundary), [`lem-upto`](#lem-upto) | errors of the action next to the held row shrink by $L^{-1}$ in a step, in the free field; lattice regularity up to the row | proved |
| [`est-held`](#est-held) | the action with the row held is Gaussian for regular fields, at all levels; implies `est-near` | **open**, with a plan |
| [`lem-mirror`](#lem-mirror) | `est-near` on average, for two copies that share the whole row | proved with `q-paths` |
| [`lem-time`](#lem-time) | the row at time $\tau$ and any data determine $f$ up to an error $O(\tau)$ | proved |
| [`lem-moves`](#lem-moves) | $f$ changes little under many resamplings near the sphere | proved |
| [`est-mix`](#est-mix) | such resamplings forget the tube, on average; implies (H1''), and needs the decay in the rings on average | **open** |
| [`lem-count`](#lem-count) | bad rings for two copies | uses the single-path bound |
| [`lem-front`](#lem-front), [`lem-cone-transfer`](#lem-cone-transfer) | sharp fixed-angle estimate and transfer to the Wilson chart | exponent above one for a fixed angle, tending to one at small angle |
| [`lem-cap-transfer`](#lem-cap-transfer) | joined banks with a rectangular opening resolved on the reached mesh | bulk exponents below one, no moving-front summation |
| [`lem-cap-rank`](#lem-cap-rank) | singular values and the signed Wilson comparison | after one spatial mode per colour the reached remainder has every exponent below $3/2$ |
| [`lem-cap-endpoints`](#lem-cap-endpoints) | removing the auxiliary record from the leading term | conditional on the two cover estimates and the observed strip |
| [`lem-rectangular-count`](#lem-rectangular-count) | spatial corners and fixed-cover summation | the successive prefixes still need control |
| [`lem-cond`](#lem-cond), [`lem-flag`](#lem-flag) | regularity for held links at one level | conditional argument, transfer to the finer data open |
| [`lem-bulk`](#lem-bulk), [`lem-pair`](#lem-pair) | bulk comparison and fluctuations of the mean | conditional bounds, see [`open-rings`](#open-rings) |
| [`lem-local`](#lem-local) | localisation given a reached field | sampler error averaged, conditional comparison open |
| [`lem-slope`](#lem-slope), [`lem-edge`](#lem-edge), [`lem-hole`](#lem-hole) | decay of the free field next to sloped known sets and at the tube, on all scales | proved |
| [`est-form`](#est-form) | the action in a ring is close to the free one | **open**, see [`open-form`](#open-form) |
| [`est-mass`](#est-mass) | angular Hessian for variable rotations | **open** for the full joint graded law |
| [`lem-mean`](#lem-mean), [`lem-mass`](#lem-mass) | constant rotations on a planar patch and a deterministic block bound | quadratic comparison and conditional block estimate |
| [`lem-patch-integral`](#lem-patch-integral) | (WH), both normalised Wilson marginals on a resolved patch | fixed-period estimate under the joint chart inputs |
| [`lem-fine-angular`](#lem-fine-angular) | (WF), finer data held and auxiliary links integrated out | sampled patch Hessian, with the covariance estimate (WC) |
| [`lem-angular-window`](#lem-angular-window), [`lem-angular-extension`](#lem-angular-extension) | uniform common rotation and joint patch extension | true marginal on the specified windows, negligible integrated variation for (WE) |
| [`lem-angular-array`](#lem-angular-array), [`lem-wall-moments`](#lem-wall-moments) | true array law before disintegration | mean estimate and all fixed moments |
| [`lem-conditional-inverse`](#lem-conditional-inverse), [`lem-observed-transport`](#lem-observed-transport) | conditional inverse and observed frames | controls spatial averages simultaneously |
| [`lem-angular-response`](#lem-angular-response), [`lem-nested-frames`](#lem-nested-frames), [`lem-retained-join`](#lem-retained-join), [`lem-relative-primitive`](#lem-relative-primitive) | two histories with common observations | weak angular bound for retained paths |
| [`lem-crossing-lift`](#lem-crossing-lift), [`lem-measured-penalty`](#lem-measured-penalty) | quadratic comparison for the added observation | supplies a weaker reference term |
| [`lem-mixed-score`](#lem-mixed-score) | mixed velocities | conditional score bound |
| [`lem-graded-local-law`](#lem-graded-local-law), [`lem-increment-sum`](#lem-increment-sum) | local reverse integrals and their flat part | finite-period argument on the straight common window |
| [`lem-coherent-shift`](#lem-coherent-shift), [`lem-vertical-cost`](#lem-vertical-cost) | two opposite shifts and the exact minimisation in a fibre | determinant correction included |
| [`lem-connected-integration`](#lem-connected-integration), [`lem-all-fine-levels`](#lem-all-fine-levels) | eliminating a connected set of links | short level intervals, then the fine levels with the crossing grid held on flat banks |
| [`lem-pinned-crossing`](#lem-pinned-crossing), [`lem-pf-transfer`](#lem-pf-transfer) | angular marginal of the full array, (PF9) | proposed proof for prescribed smooth large-scale directions, needs independent review |
| [`lem-return-hessian`](#lem-return-hessian), [`lem-angular-subspace`](#lem-angular-subspace), [`lem-angular-schur`](#lem-angular-schur) | (RH), (SH), (AH) on a flat array | proposed simultaneous estimate on a square, including fast angular adjustment, needs independent review |
| [`lem-angular-probe`](#lem-angular-probe) | (AP) for prescribed directions of the inverse of the restricted Hessian | uses (AH) and the transported error moments, needs independent review |
| [`lem-bump`](#lem-bump), [`lem-slit`](#lem-slit) | decay in the free form | flat directional estimate with the positive angular term supplied |
| [`lem-diag`](#lem-diag), [`lem-gauge`](#lem-gauge), [`lem-cov`](#lem-cov), [`lem-density`](#lem-density) | decay under perturbation | requires the stated free projection, lifting and cell bounds |
| [`lem-gas`](#lem-gas), [`lem-extra`](#lem-extra) | irregular cells as a small potential, or as data | proved; use in [`open-form`](#open-form) |
| [`lem-holes`](#lem-holes) | the step of Core with prescribed regions | proved |
| [`lem-single`](#lem-single), [`lem-weight`](#lem-weight) | irregular cells are rare | proved |
| [`lem-nested`](#lem-nested) | the count of irregular rings in `q-paths` | proved |
| [`thm-main`](#thm-main) | second route: `est-S` implies (H1') for the periodic law | proved |
| [`lem-ergodic`](#lem-ergodic) | then (H1') holds for almost every ergodic state | proved |
| [`lem-field`](#lem-field) | the physical space is $L^2$ of the continuous field at the row | proved with `q-loops` |
| [`lem-comm`](#lem-comm) | operators of $Z(M_R)$ commute with limits of readings off the sphere | proved with `q-loops` |
| [`lem-germ`](#lem-germ) | (H1'') implies (H1) | proved with `q-loops` |
| [`est-S`](#est-S) | the row off the sphere restricts the layer | **open**, plausible by [`chk-S`](#chk-S) |
| [`est-A2`](#est-A2), [`est-A3`](#est-A3) | the same with averages of the row; routes to `est-S` | open |
| [`est-G`](#est-G) | averages from the row and from $V_q$ agree | open |
| [`est-cov`](#est-cov) | covariance bound used in `step-B` | follows from `est-P`, see [`lem-decay`](#lem-decay) |
| [`est-P`](#est-P) | second route: decay with exponentially rare bad rings | open, see [`open-P`](#open-P) |
| [`est-L`](#est-L) | data on finer scales keep convexity | open |
| [General lemmas](#general-lemmas) | clusters, energy, information | proved, see each hypothesis |

*Quoted results.* Only the tex files count as established. Results that exist only in the notes have to be
rechecked. "Read" means that I followed the argument, taking its own inputs as given.

| Label | Needed for | Source | Check |
|---|---|---|---|
| [`q-recovery`](#q-recovery) | `thm-main` | [proof here](#proof-of-q-recovery) | proved from the tex files |
| [`q-loops`](#q-loops) | `lem-comm`, `lem-germ` | measured comparison | rechecked, except three statements listed there |
| [`q-global`](#q-global) | `lem-routes` | global estimate | read; inputs not rechecked |
| [`q-noise`](#q-noise) | `thm-main` | [proof here](#proof-of-q-noise) | proved from the tex files |
| [sharp law](YM4_Sphere_Localisation.md#the-sharp-strength) | `est-A3` | mass gap and force notes | not rechecked |
| [`q-reverse`](#q-reverse) | `est-A3` | [`p-convex`](#p-convex) | proved from the tex files |
| [`q-decay`](#q-decay), [`q-extra`](#q-extra) | second route | decay notes | read; inputs not rechecked |
| [`q-sums`](#q-sums) | `est-mass` | local sums note | rechecked with its inputs |
| [`q-paths`](#q-paths) | `lem-tube` | sparse decay note, shell note | rechecked with its inputs |
| [`q-pinned`](#q-pinned) | `est-L` | pinned force note | read; inputs not rechecked |

## Notation

* $a_l=L^{-l}$ in fixed units. A larger index is a finer mesh.
* $V_l$ is the reached field at mesh $a_l$. $X_l$ is the coefficient of the classical action in its
  density, and $X_l=\nu l+O(l^{7/8})$ by [the sharp law](YM4_Sphere_Localisation.md#the-sharp-strength).
* $X_0$ is the microscopic zero row, and $S_g$ consists of all its links at distance at least $g$ from the
  sphere.
  The *tube* consists of the links closer to the sphere.
* $F$ is a bounded compact packet of positive clearance, and $f=\mathbb E[F\mid X_0]$.
* (H1') says that every such $f$ is an $L^2$ limit of bounded functions of the $S_g$, $g>0$, in the ordered
  limits.
* (H1'') says that $f$ is a limit of functions of $V_l$ near time zero, in a layer that is thin compared with
  the gap. It is stated in
  [the direct argument](#the-direct-argument-in-the-tube). This is the form used for (H1).
* $C$ denotes constants that may change. $\delta>0$ is small and fixed.

## Quoted results

<a id="q-recovery"></a>**`q-recovery`.** Let $m=\lceil l^{34}\rceil$, and let $Y$ be $V_l$ on the levels
$|t|\le m$, in a box of side $a_l^{-C}$ with a large $C$. Then
$$
  \|f-\mathbb E[F\mid Y]\|_2^2\le l^Ca_l,\qquad \|\mathbb E[F\mid Y]\|^2\ge\|f\|^2-l^Ca_l .
$$
[Proved below](#proof-of-q-recovery) for the periodic Wilson law.

<a id="q-global"></a>**`q-global`.** Let $W_l^0$ be the spatial average of $X_0$ at scale $a_l$, and $Z_l$
the same after independent Haar rotations at the sites and independent noise. At fixed $l$, $Z_l$ can be
computed from $S_{g_k}$ and seeds. The error tends to zero in variation as $k\to\infty$, jointly with the
original field. More noise is allowed. Source:
[the global estimate](../Archive/06-Spatial-reconstruction/YM4_Spatial_Global.md), with
[the check at fixed gap](YM4_Sphere_Localisation.md#check-of-g). There $g_k\asymp(1+\log k)^2a_k$.

<a id="q-noise"></a>**`q-noise`.** The last noise of $V_l$ equals heat noise of time $s_l=a_l^{o(1)}$
applied to a positive density, on all links at once, up to a prescribed power of $a_l$ in variation.
Write $V^s$, $0\le s\le s_l$, for the field with heat noise of time $s$. So $V^{s_l}=V_l$.
[Proved below](#proof-of-q-noise).

<a id="q-reverse"></a>**`q-reverse`.** Given $V_i$, one finer field has on regular fields a potential with
Hessian at least $cX_i$ and exponentially decaying rows. Any subset of its links may be held. This gives
exponential decay of correlations. This is [`p-convex`](#p-convex), proved below.

<a id="q-decay"></a>**`q-decay`.** Let $A$ be a box of size $d$ at time distance comparable with $d$, and
$b=i^{\delta'}$ with $d\asymp a_i$. Given the sides $S$, the box is independent of the row data and of
the exterior of radius $bd$. The relative error is $Cb^{-2+\rho}$ and the additive error $O_q(i^{-q})$ for
every $q$. Source: (1) of
[the conditional decay](../Archive/03-Conditional-prediction/YM4_Conditional_Decay.md).

<a id="q-extra"></a>**`q-extra`.** In `q-decay` one may add to the row data a box of radius $r$ about a point
of the row at distance $z$. The squared error grows by $C(r/(d+|z|))^4$. Source: (1) of
[the note on extra observations](../Archive/03-Conditional-prediction/YM4_Local_Extra_Observations.md).
The relative form of `q-decay` holds as well, with $\lambda^{1-\rho}$ in place of $b^{-2+\rho}$, where
$\lambda^2$ is the squared error. The proof there uses a second moment only for the pairing with the
residual of the velocities. By the moment bound after (6) of
[the shell calculation](../Archive/04-Wilson-RG/YM4_Wilson_Shell_Decay.md#the-unweighted-comparison-and-colour-cancellation)
this pairing is at most $C_p\lambda$ in every $L^p$. The comparison with three copies then applies.

<a id="q-paths"></a>**`q-paths`.** Take nested surfaces with ratio $b$ and two paths that are conditionally
independent given observations between the surfaces. The influence of the outermost on the innermost
surface is at most the mean of a product of factors, one per ring. Each path has its unconditioned law on
average. So the rings with a bad ratio are controlled by a simultaneous count for the original field.
Source: (5) and the count in
[the sparse decay note](../Archive/03-Conditional-prediction/YM4_Sparse_Conditional_Decay.md#an-identity-for-two-paths-with-common-observations).

*Cutoff.* The estimates behind `q-paths` are stated for mesh indices between $\eta K$ and
$K-C_0\log K$, with $K$ the cutoff. They also hold for indices $j\in[\eta l,l]$ at every cutoff
$K\ge l+C_0\log l$, with $l$ in place of $K$ and additive errors $e^{-cl^{3/2}}$. In the proofs $K$
only bounds strengths and enters logarithms:

* [the nested count](../Archive/04-Wilson-RG/YM4_Nested_IV_Defects.md#moving-a-witness-away-from-the-point)
  uses $O(\log K)$ steps next to $j$;
* [the weighted reverse estimate](../Archive/04-Wilson-RG/YM4_Weighted_Reverse.md#the-starting-scale-and-propagation)
  does the same. Finer levels enter through the global reverse sampler, with error $e^{-cj^{3/2}}$.

*Recheck of `q-paths`.* I have rechecked the argument with its inputs. In the main route it is used for one
window of indices $[\alpha k,k]$, with $k$ in place of $K$ in the powers and logarithms.

* *Single failures at many scales.* This is `lem-nested`.
* *[The weighted reverse estimate](../Archive/04-Wilson-RG/YM4_Weighted_Reverse.md).* It compares the inner
  field with a kernel of the reached field, with a weight $w$ from outside. The error is a small multiple of
  $\mathbb Ew$, plus $e^{C(\log k)^2}\mathbb E[wD]$ with the local charge $D$ of `lem-nested`, plus
  $e^{-ck^{3/2}}$. One step uses the first-norm
  inequality $\int|g-\bar g|\le C\lambda^{-1/2}\int|\nabla g|$ for a potential with second derivative at least
  $\lambda$. This holds, since $|\nabla P_tb|\le(\lambda/(e^{2\lambda t}-1))^{1/2}\|b\|_\infty$ and the
  integral over $t$ is $\pi/(2\sqrt\lambda)$. The convexity is `p-convex`. There are $C\log k$ steps, each
  with a factor $k^C$. The product
  $e^{C(\log k)^2}$ is less than $e^{c(\log k)^5}$. The starting scale is `p-sample`.
* *A ring event and a weight outside.* By (3) of [the shell
  calculation](../Archive/04-Wilson-RG/YM4_Wilson_Shell_Decay.md) a local event of a ring is independent of
  the weight, up to a factor two and the errors above. The velocities vanish near the centre and outside. With
  the ring at distance $D$ in mesh units and the hole of radius $d=D^{1/20}$, the unwanted term is at most
  $d^4D^{-1}=D^{-4/5}$ up to logarithms.
* *Several rings.* Apply this to one ring after the other, with the events of the other rings as weight. There
  are $Ck/\log k$ rings, so the absolute errors $e^{-ck^{3/2}}$ are harmless. For a set $J$ of rings the
  probability is at most $k^{-q|J|}$.
* *Two paths.* A bad ratio between different paths is moved to one path. The change of measure costs a factor
  $2^{|I|}$ and a square root.

The ring events in `lem-tube` are functions of all links in the ring, including the known links and the data
$\mathcal N$. This is allowed.

<a id="q-pinned"></a>**`q-pinned`.** Let $y$ be the field after several steps of total ratio
$b\le K^{\epsilon_0}$, and $B$ a set of links of the input, such as the two sides of the row. On a box of
side $K^{1/2000}$, off an event of superpolynomially small probability,
$$
  -X^{-1}\nabla_y^2\log p(y\mid B)=S_B+O(K^{-1/10}),
$$
where $S_B$ is the minimised flat form with $B$ held. Source: (4) of
[the pinned force note](../Archive/08-Currents-and-forces/YM4_Pinned_RG_Force.md). The input there is the
density without further data.

## Proof of `q-noise`

<a id="p-heat"></a>**Lemma `p-heat`.** Let $G$ be a compact connected Lie group in a faithful unitary
representation,
$\varphi(u)=\frac12\|1-u\|^2$ and $k=Z^{-1}e^{-X\varphi}$. Let $p_s$ be the heat kernel of $\frac12\Delta$.
There are $\theta_0,C$ depending only on $G$ such that for $X\ge4$, $0<\theta\le\theta_0$ and $s=\theta/X^2$
there is a probability density $\hat h>0$ with
$$
  k\ge(1-\varepsilon)\,p_s*\hat h,\qquad\varepsilon\le C(C\theta)^{X/2-1}.
$$

*Proof.* $\varphi$ is a polynomial in the matrix entries, so it extends to the complexified group. A complex
displacement of size $r\le1$ changes it by at most $Cr$. By Cauchy's estimate a product of $q$ left-invariant
derivatives satisfies $|L^qk|\le C^qq!\,r^{-q}e^{CXr}k$. For $q\le X$ take $r=q/X$. This gives
$|L^qk|\le(CX)^qk$. Put
$$
  h_t=\sum_{n=0}^N\frac{(-t\Delta/2)^n}{n!}k,\qquad N=\lfloor X/2\rfloor-1 .
$$
For $t\le s$ the $n$th term is at most $(C\theta)^nk/n!$. So $\frac12k\le h_t\le2k$ for small $\theta_0$. The
derivative of $p_t*h_t$ telescopes, and
$$
  p_s*h_s-k=\int_0^sp_t*\Big(\frac\Delta2\,\frac{(-t\Delta/2)^N}{N!}\,k\Big)dt .
$$
The bracket is at most $s^{-1}(C\theta)^{N+1}k$. Since $X\varphi$ has Lipschitz constant $CX$ and
$X\sqrt t\le1$, also $p_t*k\le Ck$. So $|p_s*h_s-k|\le C(C\theta)^{N+1}k$. Take $\hat h=h_s/\int h_s$.
$\square$

*Proof of `q-noise`.* Given the preceding history, the last noise of $V_l$ is independent over the links, with
density proportional to $\exp(-X\|Y_e-V_e\|^2/2s_0)$ for the fixed step parameter $s_0$, by [IV 1966]. This is
the density of `p-heat` about the centre $Y_e$, with $X/s_0$ in place of $X$. Take
$\theta_l=ce^{-Ml/X_l}$ with small $c$ and large $M$. Then $\varepsilon\le Ce^{-cMl}$. The box has at most
$a_l^{-C}$ links, so all noises are replaced at once at a cost in variation that is a prescribed power of $a_l$.
The heat time satisfies $s_l^{-1}\le CX_l^2e^{Ml/X_l}=a_l^{-o(1)}$ by [`p-strength`](#p-strength). $\square$

## Proof of `q-recovery`

*Scope.* The proof is for the periodic Wilson law $\mu$ itself. All limits are ordered: first the cutoff, then
the period. Ergodic states are treated afterwards in [`lem-ergodic`](#lem-ergodic).

*Conventions.* "IV" is `INFINITE_VOLUME.tex`, cited by line. In a statement at index $j$, lengths are in units
of $a_j$. A plaquette is *bad* at threshold $\zeta$ if its chord defect is at least $\zeta$. The threshold is a
fixed small constant and may be decreased a fixed number of times. $p_K(\Lambda)$ is the pressure in physical
units.

### Reflections, strength and forward locality

<a id="p-chess"></a>**Lemma `p-chess`.** Tile the period by $|\Lambda|$ cells of side $b$, with an even number
in
every direction. Let $F_t$ be bounded functions of the links strictly inside the first cell, and $\vartheta_t$
the reflected placements of IV. Then
$$
  \Big|\mathbb E\prod_t\vartheta_tF_t\Big|\le\prod_t\mathcal N(F_t),\qquad
  \mathcal N(F)=\Big(\mathbb E\prod_t\vartheta_tF\Big)^{1/|\Lambda|}.
$$
If $|F|\le1$, and $D$ is the cube of side $2b$, then
$\mathcal N(F)\le e^{b^4(p_K(D)-p_K(\Lambda))}(\mathbb E_D|F|)^{1/16}$.

*Proof.* IV proves the case of a single function ([IV 273]). For different functions consider first one
direction with $2m$ slots and a finite set $\mathcal S$ of functions. For a sequence $(G_j)$ in $\mathcal S$ let
$Z(G)$ be the expectation. Reflection in a cut and Cauchy–Schwarz give $|Z(G)|^2\le Z(G^+)Z(G^-)$. Here
$G^\pm$
are the sequences obtained by reflecting one half, and their entries are again in $\mathcal S$. For
$\epsilon>0$ let
$$
  \rho(G)=|Z(G)|\prod_j(\mathcal N(G_j)+\epsilon)^{-1}.
$$
Then $\rho(G)^2\le\rho(G^+)\rho(G^-)$, so both reflections of a maximiser are maximisers. Take a maximiser with
the longest constant run. If the run is shorter than $m$, reflect at its end and keep the half containing it.
This doubles the run, a contradiction. If it has length at least $m$, keep a half inside it. So a constant
sequence is a maximiser, and there $\rho\le1$. Let $\epsilon\to0$. Apply this in the four directions in turn.
The last bound is [IV 742] with 16 cells, keeping one factor. $\square$

<a id="p-strength"></a>**Lemma `p-strength`.** $cj^{1/4}\le X_j\le Cj$ for large $j$ below the cutoff.

*Proof.* The upper bound follows from the bounded increments [IV 2242]. If $K-j$ is bounded, the lower bound
follows from them and the bare coupling. Otherwise let $P=2L^pa_j$ with fixed large $p$, $s=L^2$ and
$d=\dim G$. The last display before the comparison with $5P$ in [IV 3563] gives
$$
  \log Z_K(P)-s^{-4}\log Z_K(sP)\ge\tfrac d2(1-3s^{-4})\log j-O(\log\log j).
$$
The bounds [IV 2252] at the stop $j$, where both cubes have a fixed number of sites, bound the same difference
above by $\frac d2(3-s^{-4})\log X_j+O(1)$. The extensive constants cancel. The ratio of the two coefficients
exceeds $\frac14$ for $L\ge3$. $\square$

<a id="p-pressure"></a>**Lemma `p-pressure`.** For compatible cubes of sides $b\le T$ with $b\ge a_j$ and
$b/a_j\le j$, $b^4|p_K(b)-p_K(T)|\le C(1+\log j)$. For two sides at least $T_0$ of fixed large size the
pressures
differ by at most $C/T_0$.

*Proof.* Stop both integrals at a common mesh at which the smaller cube has a large but bounded number of sites.
By [IV 2252] and `p-strength` the reduced log mass per site lies between $-C(1+\log j)$ and $C$, and the
extensive constants cancel. The second statement is in [IV 2386]. $\square$

<a id="p-forward"></a>**Lemma `p-forward`.** Let $E$ be a set of links at mesh $a_j$ and $\rho\ge Ca_j$. For
$k\ge j$ put $w_k=c\rho L^{-(k-j)/2}$, with $\sum_kw_k<\rho/2$.

1. Let two microscopic fields agree within distance $\rho$ of $E$. With common seeds, the outputs on $E$ agree
   except with probability at most $C\sum_{k\ge j}n_k(1+k)e^{-cw_k/a_k}$. Here $n_k$ is the number of links at
   mesh $a_k$ within distance $\rho$ of $E$.
2. Take disjoint cells and in each a set $E$ of outputs at distance at least $\rho$ from its boundary. Compare
   the joint conditional law of all these outputs given the microscopic field with the product of the laws
   computed in the separate cells with arbitrary completion. The two densities bound each other up to the factor
   $\exp\big(C\sum_{\rm cells}\sum_{k\ge j}n_k(1+k)e^{-cw_k/a_k}\big)$.

*Proof.* At the step with output mesh $a_k$ discard a strip of width $w_k$. The local choices and tests in the
remaining patch agree, also at ties. By the weighted comparison in [IV 1553] the drift centres kept there differ
by at most $Ce^{-cw_k/a_k}$. The final noise of a link has a log density with Lipschitz constant $C(1+k)$ in its
centre, by [IV 1966] and `p-strength`. For 1 couple the noises by their common parts and sum over the links and
steps. For 2 multiply the ratios of the noise densities. This bound is uniform in the discrete choices and in
all
inputs outside the patches, so it survives integration over them. $\square$

### Bad plaquettes

<a id="p-bad"></a>**Lemma `p-bad`.** Let $b_j=L^{\lfloor(\log_Lj)/64\rfloor}$. On a cube of side between fixed
multiples of $b_ja_j$, the probability of a bad plaquette at mesh $a_j$ is at most $\exp(-cj^{1/4})$.

*Proof.* Use the density [IV 2212] and divide by its extensive constant. If a test fails, the labelled
coefficients have the price $e^{-\lambda X_j}$ per label by [IV 3079]. The remaining sum is at most
$e^{Cb_j^4}$,
and the classical action is nonnegative. If no test fails but the plaquette is bad, the action is at least
$c\zeta^2X_j$. The total mass is at least $\exp(-Cb_j^4(1+\log X_j))$, from links within $cX_j^{-1/2}$ of one.
Since $b_j^4\log j=o(j^{1/4})$, `p-strength` gives the claim. $\square$

<a id="p-sparse"></a>**Lemma `p-sparse`.** Fix $A$. Under $\mu$, on every large period, a given box of side
$j^A$ has
more than $j^3$ bad plaquettes with probability at most $e^{-cj^2}$. The same holds for links whose last noise
exceeds a fixed threshold, and for both meshes of one step.

*Proof.* Use cells of side comparable with $b_ja_j$, with a bounded number of offsets, so that every plaquette
is
central in some cell. For $n$ disjoint cells replace the field at mesh $a_j$ by independent local
computations. By
`p-forward` 1, applied successively to disjoint sets of seeds, the probability of mismatches in $n$ given
cells is
at most $e^{-cb_jn}$. The local probability of a central bad plaquette is a function of the microscopic cell. By
`p-chess`, `p-pressure` and `p-bad` its norm is at most
$$
  e^{C(1+\log j)}\big(e^{-cj^{1/4}}+e^{-cb_j}\big)^{1/16}\le e^{-c'b_j}.
$$
So $n$ given cells all have central bad plaquettes with probability at most $e^{-cb_jn}$. Split into
mismatches and
local failures by Cauchy–Schwarz. More than $j^3$ bad plaquettes need $n\ge cj^3b_j^{-4}$ cells for some
offset.
There are at most $e^{C_An\log j}$ choices, and $b_jn\ge cj^{2.9}$. The noises are independent given the
centres,
with the same exponential bound. $\square$

<a id="p-fill"></a>**Lemma `p-fill`.** For $\delta_0>0$ there is $\zeta>0$ such that the following holds. If
all boundary
plaquettes of a four-dimensional cube have defect below $\zeta$, the interior links can be changed so that every
plaquette of the cube has defect below $\delta_0$. The boundary links are kept.

*Proof.* *Lift.* Lift the boundary links to the simply connected cover. The products around unit squares
differ from
the small lifts of the plaquettes by elements of the finite kernel. These form a two-cocycle, because for small
$\zeta$ the six faces of a cube multiply to one. The boundary is a three-sphere, so the cocycle is a coboundary.
Change the lifts by a central cochain. Then all lifted plaquettes are small.

*Frames.* We construct vertex frames on the boundary in which every link is within $C/B+C_B\zeta$ of one, for a
large integer $B$. Tile the faces by boxes with sides between $B$ and $2B$. In a tree gauge the links of a box
are
$O_B(\zeta)$. Choose frames at the coarse vertices, then on edges, squares and cubes in turn. At each stage
the frames
on the boundary of the box give, after scaling, a map with bounded Lipschitz constant into the group. It
extends to the box with a bounded constant, because $\pi_0,\pi_1,\pi_2$ of the group vanish and the maps with
a given
constant form a compact family. For a cube of side less than $B$ use the tree gauge on its boundary.

*Interior.* Extend the frames arbitrarily to the interior and set all interior links to one in these frames. A
plaquette not in the boundary has at most four factors, all small. Take $B$ large and then $\zeta$ small.
$\square$

In a box with at most $Cj^3$ bad plaquettes, cover them by cubes of bounded side and merge cubes that are
close. The
sum of the sides stays $O(j^3)$. So all bad plaquettes are removed by changing at most $Cj^{12}$ links.

### The logarithm of the density

Write the density at mesh $a_j$ as $e^{b|\Lambda|-S(V)}F_B(V)$ with [IV 2212]. Here $S$ contains the classical
action
and all ordinary corrections, $B$ is the set of failed plaquettes, and $F_D$ is the coefficient of the labels
$D$. So
$F_\emptyset=1$. By [IV 3079] the records of $S$ through a site have sum at most $C(1+X_j)$, with an
exponential weight
in the size of the support. The labelled records have sum at most $\frac12$. The finite corrections are
exponentially
small in the shortest period.

<a id="p-mandatory"></a>**Lemma `p-mandatory`.** Let $r=\lceil j^{24}\rceil$. Let $V$ have at most $Cj^3$ bad
plaquettes in every
box of side $j^{100}$. Join failures at distance at most $10r$ to components $C$. Let $f_C$ be the coefficient
of the
labels in $C$, computed with the records of size less than $r$ only. Then
$$
  e^{-C_1j^{13}}\le|f_C|\le1,\qquad
  \Big|\frac{F_B(V)}{\prod_C|f_C(V)|}-1\Big|\le|\Lambda|e^{-cr}.
$$
For every $V$, $F_B\le\prod'|f_C|\,\exp(C|\Lambda|e^{-cr})$. Here $\prod'$ is over the components with at most
$Cj^3$ members, diameter at most $Crj^3$ and $|f_C|\ge e^{-C_1j^{13}}$.

*Proof.* *Absolute bound.* For every set of labels the sum of the absolute values of the products of records
is at most
one. This follows by summing over the record containing a given label, and induction. Deleting the records of
size at
least $r$ costs at most $Cne^{-cr}$ for $n$ labels.

*A lower bound for the full coefficient.* A change of one output link changes the log of the density by at most
$C(1+X_j)$, by the last noise [IV 1966], and $S$ by at most the same. So if $V'$ has no failures and differs
from $V$ on
$n$ links, then $|F_B(V)|\ge e^{-C(1+X_j)n}$.

*One component.* A component has at most $Cj^3$ members, hence diameter at most $Crj^3$. Enclose it in a cube
of side
$O(rj^3)$ whose boundary has a layer of width $30r$ without failures. Fold the cube to a periodic quotient.
Plaquettes
go to plaquettes or to one, so the quotient has $O(j^3)$ bad plaquettes. By `p-fill` they are removed by
changing
$O(j^{12})$ links. So the full coefficient on the quotient is at least $e^{-Cj^{13}}$. The truncated
coefficient differs
from it by $e^{-cr}$ and factors over the components, with all factors at most one. This gives the lower bound
for
$|f_C|$.

*Reinsertion.* Divide the contribution of a set of deleted records by $\prod_Cf_C$. The components without a
label in
these records cancel. A record of size $s$ meets at most $1+Cs/r$ components. Their inverse factors cost
$\exp(C_1j^{13}(1+Cs/r))$, which is absorbed by half of the exponential weight $e^{cs}$, $s\ge r$. Sum over
the deleted
records. For general $V$ apply this only to the components in $\prod'$, and use the absolute bound for the
others.
$\square$

So on sparse fields the log density is $b|\Lambda|$ plus a sum of local readings of radius $j^{30}$, up to
$|\Lambda|e^{-cr}$.

### Resampling one step

Let $U$ be the input of a step and $V$ its output at mesh $a_j$. Let $D$ be the input in the coordinates of
the forest
[IV 1705], together with the uniform variables of the local choices [IV 1726]. Attach every coordinate to a
nearby output
site. Given $D$, the output has the product noise density about its centres.

<a id="p-convex"></a>**Lemma `p-convex`.** Consider a region where the output has small plaquettes and the
input links are
$e^{v_e}\widehat V_e$ with $|v_e|\le\rho_0$. Here $\widehat V$ is the local flat extension of $V$. Hold any
subset of the
coordinates. Up to a term $O(e^{-cr})$, the potential $S_*$ of the other $v_e$ inside, given everything else,
satisfies
$$
  S_*''\ge cX,\qquad\sup_i\sum_ke^{c'd(i,k)}\|(S_*'')_{ik}\|\le CX .
$$
For functions $F_1,F_2$ of $v$ whose gradients live on sets at distance $d_0$,
$$
  |\operatorname{Cov}(F_1,F_2)|\le CX^{-1}e^{-cd_0}\|\nabla F_1\|_2\|\nabla F_2\|_2 .
$$

*Proof.* *Leading part.* On flat data the Hessian of the action plus the noise term is at least $cX$ with
exponentially
decaying rows, by [IV 2828] and the inputs [IV 2573]. The third derivatives have decaying rows on a smaller
chart. Cut
the Hessian into large fixed boxes, at an error $O(X/s^2)$ for boxes of side $s$. In a box choose a tree gauge
in which
the data are within $C_s(\zeta+\rho_0)$ of the flat ones. Take $s$ large and then $\zeta,\rho_0$ small.

*Corrections.* The ordinary corrections have bounded weighted derivatives through order two on their charts.
If a record
uses auxiliary arguments, move them to $\widehat V$ first. By the fold identity [IV 3140] this changes the sum
by
$O(e^{-cr})$. The Haar term is bounded. All this is $O(1)$, and $X\to\infty$ by `p-strength`. Restricting to a
subset of
the coordinates preserves both bounds.

*Covariance.* Solve $-\Delta u+\nabla S_*\cdot\nabla u=F_1-\mathbb EF_1$ with Neumann conditions on the
product of the
balls. Let $\omega_i=e^{\gamma d(i,\operatorname{supp}\nabla F_1)}$. Differentiate the equation and pair with
$\omega^2\nabla u$. The second derivatives and the boundary of the balls give nonnegative terms. The Hessian
conjugated
with $\omega$ differs from $S_*''$ by at most $C\gamma X$. So $\|\omega\nabla u\|_2\le CX^{-1}\|\nabla
F_1\|_2$ for
small $\gamma$. Now $\operatorname{Cov}(F_1,F_2)=\mathbb E\nabla u\cdot\nabla F_2$. $\square$

<a id="p-step"></a>**Lemma `p-step`.** Let $A$ be a box of side at most $4j^{60}$, $A^+$ its neighbourhood of
radius
$j^{60}/2$, and $E$ a set of input coordinates outside $A$. On a fixed physical cube, for large $j$,
$$
  \mathbb E\big\|\mathcal L(D_A\mid V,D_E)-\mathcal L(D_A\mid V_{A^+},D_{E\cap A^+})\big\|\le e^{-j^{3/2}} .
$$

*Proof.* Let $\mathsf C=(V_{A^+},D_{E\cap A^+})$, and take two copies of all data that are independent given
$\mathsf C$. It is enough
to exchange $D_A$ between the copies at the stated cost.

*Bands.* In $A^+\setminus A$ there are at least $cj^{15}$ separated bands of width $j^{45}$ around $A$. By
`p-sparse`,
off an event of probability $e^{-cj^2}$, the two copies together have at most $Cj^3$ violations of the
conditions of
`p-convex`. Indeed, where the input plaquettes in a large fixed neighbourhood are small, the input is close to
$\widehat V$. So one band satisfies the conditions in both copies. Take the first such band.

*Exchange.* Exchange all coordinates not in $\mathsf C$ on the inner side of the middle third of this band.
The number of bad
plaquettes of the two copies together, the failures of the earlier bands and the choice of the band do not
change. By
`p-mandatory` the log densities are sums of local terms of radius $j^{30}$, up to $e^{-cj^{24}}$. The noise
centres
have the same locality by `p-forward`. Integrate the free variables in the middle third over their balls. Let
$K(L,R)$ be
the integral for data $L$ and $R$ on the two sides. Changing $L$ and $R$ adds to the potential two functions
with
gradients near the two ends. Interpolating between them keeps the bounds of `p-convex`, so
$$
  \Big|\log\frac{K(L,R)K(L',R')}{K(L,R')K(L',R)}\Big|\le j^CX^Ce^{-cj^{45}}+Ce^{-cj^{24}}\le e^{-cj^{24}/2}.
$$
All other terms see one side only and cancel. The function being tested does not depend on the integrated
variables,
since the coordinates of $E$ in $A^+$ belong to $\mathsf C$. Sum over the choices of the band. $\square$

<a id="p-sample"></a>**Lemma `p-sample`.** On a fixed physical cube there is a joint law of $V_r$ and a
microscopic field
$\widehat U$ within $Ce^{-cr^{3/2}}$ in variation of the true one. Here $V_r$ has its true law. Every link of
$\widehat U$
is a function of $V_r$ and of independent variables, all within distance $Ca_r(1+r)^{60}$ of the link.

*Proof.* At a step divide the output lattice into boxes of side between $j^{60}$ and $3j^{60}$, coloured so
that boxes of
one colour have distance at least $j^{60}$. Sample the colours in turn. For the box $A$ use the true
conditional law given
$V_{A^+}$ and the coordinates already drawn in $A^+$, with an independent uniform variable at $A$. By `p-step`
the total
error of the step is at most $e^{Cj}e^{-j^{3/2}}$. The free gauges of the forest are independent Haar
variables. Do this
for the steps $j\ge r$. The history is a Markov chain in both directions, so the errors add. The ranges
$Ca_jj^{60}$ are
summable. $\square$

### The exterior is almost independent given the coarse field

Let $E$ be a set of links in a fixed compact region and $\rho=\rho_r=Ca_r(1+r)^{62}$. Define a new draw $U'_E$
as follows. Compute
the links of $V_r$ near $E$ by a local forward computation from the links of $U$ within $\rho$ of $E$,
completed by independent Haar
links. Then apply the reverse sampling of `p-sample` on a fixed cube around $E$. For a reading $R$ of $U_E$
let $R^{(r)}$ be the mean
of $R(U'_E)$ given $U$.

<a id="p-exterior"></a>**Lemma `p-exterior`.** Let $\mathcal O$ be the whole field at distance more than
$2\rho$ from $E$, and
$|R(u,w)|\le1$. Then $|\mathbb E_\mu R(U_E,\mathcal O)-\mathbb E_\mu R(U'_E,\mathcal O)|\le Ce^{-cr^{3/2}}$ in
the ordered limits. The
bound is uniform in $R$, which may depend on the cutoff. In particular $|\mathbb E_\mu[(R-R^{(r)})G]|\le
Ce^{-cr^{3/2}}$ for readings
$R$ of $U_E$ and $G$ of $\mathcal O$ bounded by one.

*Proof.* *On the fixed cube.* Let $\widehat U$ be the field of `p-sample`. Given $V_r$, its parts on $E$ and
on $\mathcal O$ use
disjoint sets of independent variables. So drawing the part on $E$ afresh from the same $V_r$ does not change
the law of
$(\widehat U_E,\widehat U_{\mathcal O})$. By `p-sample` this holds for $U$ up to $O(e^{-cr^{3/2}})$. Replace
$V_r$ near $E$ by the local
forward computation with `p-forward` 1.

*Compact dependence on the large period.* Let $R$ depend on $\mathcal O$ only in a cell around $E$, and
$P=R(U_E,\mathcal O)-\mathbb E[R(U'_E,\mathcal O)\mid U]$. Apply `p-chess` to the function $P$ of the cell. On
the cube of 16 cells the other
15 factors are bounded by $2^{15}$ together and lie outside the neighbourhood of $E$. So they can be included
in $R$, and the first
part bounds the expectation. The 16th root changes only the constants.

*General dependence.* Keep the links in the wall of a box around $E$. By the Markov property of $\mu$,
integrate over the field
outside the box, given the walls and the interior. $\square$

### Translations

<a id="p-analytic"></a>**Lemma `p-analytic`.** Let $B$ be a reading with $|B|\le1$ in a fixed compact region.
It may depend on the
cutoff and the period. For translations in a fixed window, with cells of a fixed large size,
$$
  \limsup\mathcal N(\Delta_v^q\tau_tB)\le Cq!(C|v|)^q ,
$$
with $C$ independent of $q$ and $B$. The bound also holds on any fixed large period, for the upper limit in
the cutoff.

*Proof.* For products of loops this is `V:prop:os` and `V:lem:osarray` ([IV 3667], [IV 3730]). We list where
the proof uses
the loops.

* *Bounds on the auxiliary quotients.* For $|B|\le1$ the integral of a product of undifferenced copies is at
  most the mass
  of the quotient. This is the empty case of the same bound.
* *Cuts.* The rules for a cut use the reflections and the trace only. The difference $D=\Delta_v^q\tau_tB$
  lies on
  one side of
  every cut and is kept intact. The weighted number of its occurrences stays one.
* *The last kernel.* A displacement of the reading changes the numbers of empty steps on its two sides. The
  empty axial and
  diagonal transfer operators are positive. So the kernel $H_K(z,z')$ has bounded holomorphic extensions in
  four independent
  directions. They need only the bounds at real points. This gives equicontinuity on the mesh, so every
  subsequence has
  a convergent further one, although $B$ changes with the cutoff. The Cauchy estimates give the bound for each
  limit, hence
  for the upper limit.

The shortening to two cells per direction uses a bounded pressure cost, by `p-pressure`. $\square$

<a id="p-face"></a>**Lemma `p-face`.** Let $N=2m_0$ be the number of time steps of the period and $F$ a
bounded reading in a fixed window at
positive times. In the ordered limits $\|\mathbb E[F\mid X_0,X_i]-\mathbb E[F\mid X_0]\|_2\to0$, uniformly in
$m_0\le i<N$.

*Proof.* *Setting.* Let $T$ be the transfer operator divided by its norm, $Z_i=\operatorname{Tr}T^i$, and
$p(x)=T^N(x,x)/Z_N$
the density of one row. Let $S$ be the period. Let $n$ steps have a fixed large physical length. Let $Q$ be
the law on $[-n,n]$
of two copies of the first $n$ steps, independent given $X_0$, one of them reflected. Then
$\mathbb E_Q(\Theta F)F=\|\mathbb E_\mu[F\mid X_0]\|^2$, and by reflection
$\mathbb E_\mu(\Theta F)F=\|\mathbb E_\mu[F\mid X_0,X_{m_0}]\|^2$.

*Entropy.* Let $P$ be the measure of $2n$ transfer steps with amplitudes $\sqrt p$ at both ends. Its mass is
at most one, and
$$
  \frac{dQ}{dP}=\frac{T^{N-n}(x,y)T^{N-n}(x,z)}{Z_N^2\,p(x)\sqrt{p(y)p(z)}} .
$$
Here $T^i(x,y)^2\le T^i(x,x)T^i(y,y)$, and $T^i(x,x)/Z_i$ is a probability density. Jensen's inequality gives
$$
  \mathcal H(Q\mid P)\le2(\log Z_{N-n}-\log Z_N)\le C\frac nNS^3 .
$$
The last step uses the convexity of $\log Z_i$ and $0\le\log Z_i\le CS^3$ for $i\ge N/2$, by [IV 2386].

*Comparison.* Let $D$ be a bounded reading in a cell of side $b_0$, $|D|\le L_0$. Place $M=(S/2b_0)^3$ copies
on an even
spatial subgrid. In Schatten norms, and with `p-chess`,
$\int e^{\lambda\sum D_i}dP\le Z_N^{b_0/S}\,\mathcal N(e^{\lambda D})^M$. The entropy inequality gives
$$
  |\mathbb E_QD|\le\mathcal N(D)+C\lambda L_0^2e^{\lambda L_0}+\frac{\mathcal H(Q\mid P)+(b_0/S)\log
  Z_N}{\lambda M} .
$$
The last term is $O(S^2/\lambda S^3)$. So $|\mathbb E_QD|\le\mathcal N(D)$ in the limits, by $\lambda\to0$ at
the end.

*Continuation.* Let $g(t)$ be a limit of $\mathbb E_Q\tau_tB-\mathbb E_\mu\tau_tB$ with $B=(\Theta F)F$. By
the last bound and
`p-analytic` its differences satisfy $|\Delta_v^qg|\le Cq!(C|v|)^q$. So $g$ is real analytic. It vanishes when
the window
lies in one half. So $g(0)=0$, and the two squared norms agree in the limit. Since $\mathbb E[F\mid X_0]$ is a
projection
of $\mathbb E[F\mid X_0,X_{m_0}]$, this is the claim for $i=m_0$. For $i>m_0$ project once more, by the Markov
property. $\square$

### Gluing two pieces at a time layer

Fix a large index $i$ and a period of $N$ sites at mesh $a_i$. Let $P_N$ be the law of $V_i$, and $h$ the
entropy relative to
Haar measure. By [IV 2212] the constant $b$ is the same on all periods. Write
$$
  \log p_N(V)=N^4c_N+A_N(V),\qquad c_N=b-a_i^4p_K(Na_i).
$$
Let $D=D_i\asymp L^{\kappa i}$ with a large fixed $\kappa$, and $N\gg D$. All sizes are compatible with the
blocking. By
`p-pressure`, $|c_N-c_D|\le Ca_i^4/(Da_i)$. A change of one link changes $A_N$ by at most $Ci$.

<a id="p-local"></a>**Lemma `p-local`.** There is a reading $a$ of radius $i^{30}$ with $|a|\le Ci^C$, the
same for all periods, such that
$N^{-4}\mathbb E_{P_N}A_N\le\mathbb E_{P_N}a+e^{-ci^2}$. If $V$ is sparse at period $D$, in the sense of
`p-mandatory`, then
$|A_D(V)-\sum_za(\tau_zV)|\le D^4e^{-ci^{24}}$.

*Proof.* Let $a$ contain the records of $-S$ of size less than $r$ at a site, and $\log|f_C|/|C|$ at each
member of a component
$C$ of the product $\prod'$ in `p-mandatory`. Whether a component belongs to $\prod'$ is decided within radius
$i^{30}$.
Now use `p-mandatory` and `p-sparse`. $\square$

*The glued law.* Let $B_0=pa_i$ be a fixed physical length, larger than all packets, and $m=\lceil
i^{34}\rceil$. Take the marginal of
$P_N$ on an array of $D^4$ sites. Divide the time at the multiples of $p$. Each piece also contains $m$ levels
beyond its ends, so
two consecutive pieces overlap in $2m$ levels. Let $\mathsf Q$ be the law in which the pieces are drawn one
after the other,
each with its true conditional law given the overlap with the previous one. Then:

* every piece has its true law, and the two sides of a division are independent given the overlap, with their
  true conditional laws;
* $h(\mathsf Q)\ge h(P_N|_{\rm array})$ by strong subadditivity, and $N^4h(P_N|_{\rm array})\ge D^4h(P_N)$ by
  Shearer's inequality
  for the translates of the array, which cover every link equally often;
* a reading of radius $i^{30}$ inside the array has the same law under $\mathsf Q$ and $P_N$, since $m>2i^{30}$.

<a id="p-entropy"></a>**Lemma `p-entropy`.** $D^{-4}\mathcal H(\mathsf Q\mid P_D)\le
Ci^C/D+Ce^{-ci^2}+Ca_i^3/D$.

*Proof.* We show first that $D^{-4}\mathbb E_{\mathsf Q}A_D\ge\mathbb E_{P_N}a-Ci^C/D-Ce^{-ci^2}$. By the
second and third property and
`p-sparse`, off an event of probability $e^{Ci-ci^2}$, all boxes of side $i^{100}$ in the array are sparse. A
box meeting a division is
split between two pieces. On this event choose a large cube in the array whose boundary is at distance between
$i^{40}$ and
$2i^{40}$ from the ends. With `p-fill` remove the bad plaquettes of a smaller threshold near its boundary. In
the boundary frames of
`p-fill` set all links outside the cube to one. The new field is sparse on the period $D$, and at most
$Ci^CD^3$ links have changed.
This changes $A_D$ by at most $Ci^CD^3$. Apply `p-local`. On the exceptional event use $|A_D|\le CiD^4$. Now
$$
  D^{-4}\mathcal H(\mathsf Q\mid P_D)=-D^{-4}h(\mathsf Q)-c_D-D^{-4}\mathbb E_{\mathsf Q}A_D,\qquad
  -D^{-4}h(\mathsf Q)\le-N^{-4}h(P_N)=c_N+N^{-4}\mathbb E_{P_N}A_N .
$$
By `p-local` the two means of $a$ cancel. $\square$

Let $R$ be a reading, $|R|\le1$, in a fixed region about time zero, and $d(V)=\mathbb E[R(\widehat U)\mid
V_i=V]$ by `p-sample` on a
fixed cube. Place translates $\tau_\alpha d$ at the divisions and at an even spatial subgrid with a fixed
physical spacing, away from the
ends. Their number $M$ is comparable with $(Da_i)^4$. For a time displacement $u$ in a fixed interval put
$$
  \mathsf q(u)=M^{-1}\sum_\alpha\mathbb E_{\mathsf Q}\,\tau_{\alpha+u}d .
$$

<a id="p-division"></a>**Lemma `p-division`.** For every $M_0$ one can choose $\kappa$ such that
$|\mathsf q(0)-\mathbb E_\mu R|\le Ca_i^{M_0}$ in the ordered limits.

*Proof.* *Reduction to $\mu$.* Let $\widehat D(U)$ be the local forward average of $d$, as in `p-exterior`. By
that lemma with $G=1$,
$\mathbb E_{P_N}d=\mathbb E_\mu R+O(e^{-ci^{3/2}})$. The same holds for translates.

*Entropy.* Let $\mathcal N$ be the root on the period $Da_i$. Let $\sum_u|b_u|\le1$, $\mathsf
C=\sum_ub_u\tau_ud$ and
$\widehat{\mathsf C}=\sum_ub_u\tau_u\widehat D$. For $0<\lambda\le1$ the entropy inequality gives
$$
  \pm\sum_ub_u\mathsf q(u)\le\frac{\mathcal H(\mathsf Q\mid P_D)}{\lambda M}
     +\frac1{\lambda M}\log\mathbb E_{P_D}\exp\Big(\pm\lambda\sum_\alpha\tau_\alpha\mathsf C\Big).
$$
Integrate first over the forward transition given the microscopic field. By `p-forward` 2, with collars
$i^{62}$, the cells separate at a
factor $\exp(CMe^{-ci^{3/2}})$. The integral in one cell is at most
$1\pm\lambda\widehat{\mathsf C}+C\lambda e^{-ci^{3/2}}+C\lambda^2$. By `p-chess` the last term is at most
$\mathcal N(\widehat{\mathsf C})+C\lambda+C\lambda^{-1}e^{-ci^{3/2}}$. Choose $\lambda$. With `p-entropy`,
$$
  \Big|\sum_ub_u\mathsf q(u)\Big|\le\mathcal N(\widehat{\mathsf C})+\delta_i\sum_u|b_u|,\qquad
  \delta_i\le C\big(a_i^{-4}i^C/D+e^{-ci^{3/2}}\big)^{1/2}.
$$

*An analytic function near $\mathsf q$.* Pass to limiting seminorms along a subsequence, on the countable set
of rational combinations. The
right side is a seminorm of the pair $(\widehat{\mathsf C},b)$. By the Hahn–Banach theorem there is a linear
functional $\ell$ on the
translates of $\widehat D$, $|\ell|\le\mathcal N$, with $|\mathsf q(u)-\ell(\tau_u\widehat D)|\le\delta_i$ on
the mesh. By
`p-analytic` the function $\varphi(u)=\ell(\tau_u\widehat D)$ is analytic and bounded in a complex
neighbourhood of the interval that does
not depend on $i$.

*Continuation.* If the displaced packets lie in one piece, then $\mathsf q(u)=\mathbb E_{P_N}d$ exactly. So
$|\varphi-\mathbb E_{P_N}d|\le\delta_i$ on the mesh points of an open interval $J$. Let $\varrho$ be small and
$n_0$ a small multiple of
$\log(1/\delta_i)$. Interpolate at $n_0$ nearly equidistant mesh points in a part of $J$ of length $\varrho$.
At points within
distance $\varrho$ this gives an error at most $C^{n_0}\delta_i+C(C\varrho)^{n_0}\le C\delta_i^\gamma$. After
a fixed number of such steps the
point $0$ is reached. So $|\varphi(0)-\mathbb E_{P_N}d|\le C\delta_i^{\gamma'}$ with $\gamma'>0$ depending
only on the geometry. Choose
$\kappa$ large. $\square$

### Conclusion

*Proof of `q-recovery`.* Let $i=l$ and $|F|\le1$. All bounds are in the ordered limits.

*The glued expectation.* Let $R=(\Theta F)F$. For large $l$ the two factors use disjoint variables in
`p-sample`, so $d=d_-d_+$, and
$d_\pm$ depends on $V_l$ on one side of the division. Let $Y_\alpha$ be the overlap at the placement $\alpha$,
and
$b_{\alpha,\pm}=\mathbb E_{P_N}[\tau_\alpha d_\pm\mid Y_\alpha]$. The two sides are independent given
$Y_\alpha$ under $\mathsf Q$, so by
`p-division` and `p-face`
$$
  M^{-1}\sum_\alpha\mathbb E\,b_{\alpha,-}b_{\alpha,+}=\mathsf q(0)=\mathbb E_\mu(\Theta
  F)F+O(a_l^{M_0})=\|f\|^2+O(a_l^{M_0}).
$$

*Return to $F$.* Let $G$ be a function of $Y_\alpha$, $|G|\le1$. Compute $Y_\alpha$ by local forward rules
with collar $l^{63}a_l$ and seeds
disjoint from those for $d_+$. By `p-forward` 1 this costs at most $e^{Cl}e^{-cl^{3/2}}$. The averaged $G$
depends only on links far from
$F$. By `p-exterior` $|\mathbb E[(\tau_\alpha F-\tau_\alpha d_+)G]|\le Ce^{-cl^{3/2}}$. So $b_{\alpha,+}$ is
within $Ce^{-cl^{3/2}/2}$ of
$\mathbb E[\tau_\alpha F\mid Y_\alpha]$ in $L^2$. The same holds for $d_-$ and $\Theta F$.

*Upper bound.* Let $Y$ be $V_l$ on the levels $|t|\le m$ in a box that contains, after moving $\alpha$ to the
origin, all $Y_\alpha$. It is
computed from the raw links with $|t|\le\eta$, $\eta=l^{C}a_l$, and independent randomness. Let $k=\mathbb
E[F\mid X_\eta,X_{i_0}]$ with a
remote row $X_{i_0}$ beyond $F$. By the Markov property $\mathbb E[F\mid Y]=\mathbb E[k\mid Y]$ and
$\mathbb E[F\mid X_0,X_{i_0}]=\mathbb E[k\mid X_0,X_{i_0}]$. By `p-face` the remote row can be dropped in the
limits, and
$\|k\|^2=\mathbb E(\Theta_\eta F)F$ with the reflection $\Theta_\eta$ at time $\eta$. As a function of the
distance of the two packets this is
convex, by the spectral representation of the transfer operator, and bounded on a fixed interval. So it is
Lipschitz, and
$$
  \|k\|^2\le\|f\|^2+C\eta .
$$
Hence $\|\mathbb E[F\mid Y]\|^2\le\|f\|^2+C\eta$. The same holds for $\Theta F$.

*Lower bound.* Conditioning on more data increases the norm, so $\|b_{\alpha,\pm}\|$ is at most the norm of
the prediction from $Y$, up to
$Ce^{-cl^{3/2}/2}$. By $2b_-b_+\le b_-^2+b_+^2$,
$$
  \|f\|^2-Ca_l^{M_0}\le\tfrac12\|\mathbb E[\Theta F\mid Y]\|^2+\tfrac12\|\mathbb E[F\mid Y]\|^2
     \le\tfrac12(\|f\|^2+C\eta)+\tfrac12\|\mathbb E[F\mid Y]\|^2 .
$$
So $\|\mathbb E[F\mid Y]\|^2\ge\|f\|^2-l^Ca_l$.

*Distance.* Both $f$ and $\mathbb E[F\mid Y]$ are projections of $k$. So $\|k-f\|^2=\|k\|^2-\|f\|^2$ and
$\|k-\mathbb E[F\mid Y]\|^2=\|k\|^2-\|\mathbb E[F\mid Y]\|^2$. Both are at most $l^Ca_l$. $\square$

[IV 273]: ../../../Yang%20Mills%204/continuum_limit/INFINITE_VOLUME.tex#L273
[IV 742]: ../../../Yang%20Mills%204/continuum_limit/INFINITE_VOLUME.tex#L742
[IV 1553]: ../../../Yang%20Mills%204/continuum_limit/INFINITE_VOLUME.tex#L1553
[IV 1726]: ../../../Yang%20Mills%204/continuum_limit/INFINITE_VOLUME.tex#L1726
[IV 1966]: ../../../Yang%20Mills%204/continuum_limit/INFINITE_VOLUME.tex#L1966
[IV 1705]: ../../../Yang%20Mills%204/continuum_limit/INFINITE_VOLUME.tex#L1705
[IV 2212]: ../../../Yang%20Mills%204/continuum_limit/INFINITE_VOLUME.tex#L2212
[IV 2242]: ../../../Yang%20Mills%204/continuum_limit/INFINITE_VOLUME.tex#L2242
[IV 2252]: ../../../Yang%20Mills%204/continuum_limit/INFINITE_VOLUME.tex#L2252
[IV 2386]: ../../../Yang%20Mills%204/continuum_limit/INFINITE_VOLUME.tex#L2386
[IV 2573]: ../../../Yang%20Mills%204/continuum_limit/INFINITE_VOLUME.tex#L2573
[IV 2828]: ../../../Yang%20Mills%204/continuum_limit/INFINITE_VOLUME.tex#L2828
[IV 3079]: ../../../Yang%20Mills%204/continuum_limit/INFINITE_VOLUME.tex#L3079
[IV 3140]: ../../../Yang%20Mills%204/continuum_limit/INFINITE_VOLUME.tex#L3140
[IV 3563]: ../../../Yang%20Mills%204/continuum_limit/INFINITE_VOLUME.tex#L3563
[IV 3667]: ../../../Yang%20Mills%204/continuum_limit/INFINITE_VOLUME.tex#L3667
[IV 3730]: ../../../Yang%20Mills%204/continuum_limit/INFINITE_VOLUME.tex#L3730

## The main theorem

Let $W$ be $V^s$ on the levels $|t|\le m$, with $m=\lceil l^{34}\rceil$ as in `q-recovery`.

<a id="est-S"></a>**Estimate `est-S` (open).** For every large $l$ there is $g=g(l)>0$ such that for gauge
invariant
$\psi(W)$ with $|\psi|\le1$, uniformly in $s\le s_l$, in the ordered limits,
$$
  \mathbb E\operatorname{Var}(\psi\mid S_g)\le a_l^{-1+2\delta}\sum_e\mathbb
  E|\nabla_e\psi|^2+o(1)\qquad(l\to\infty).
$$

A smaller gap gives more data and makes the left side smaller. The useful range is $g(l)$ comparable with
$a_l$ up
to powers of $\log l$, see [`chk-S`](#chk-S). For much smaller $g(l)$ the estimate is not easier than (H1')
itself.

<a id="thm-main"></a>**Theorem `thm-main`.** `est-S` implies (H1') for the periodic law $\mu$.

*Proof.* Let $|F|\le1$ and $\psi_s=\mathbb E[F\mid W]$.

*The layer.* $V_l$ is $V^s$ with additional independent noise. So by `q-recovery`, for all $s\le s_l$,
$\|\psi_s\|^2\ge\|f\|^2-l^Ca_l$. The field $W$ is computed from the raw links of a band of width $l^Ca_l$ and
independent
randomness. So $\|\psi_s\|^2\le\|f\|^2+l^Ca_l$ and $\|f-\psi_s\|_2^2\le l^Ca_l$, as in the proof of
`q-recovery`.

*Small gradient.* By `q-noise` the field at time $s$ is heat noise applied to that at time $0$. Hence
$\frac d{ds}\|\psi_s\|^2=-\sum_e\mathbb E|\nabla_e\psi_s|^2$ in the time scale of the heat semigroup. The two
bounds for
$\|\psi_s\|^2$ give an $s\le s_l$ with
$$
  \sum_e\mathbb E|\nabla_e\psi_s|^2\le l^Ca_l\,s_l^{-1}\le a_l^{1-\delta}.
$$

*The row off the sphere.* By `est-S`, $\mathbb E\operatorname{Var}(\psi_s\mid S_{g(l)})\le a_l^\delta+o(1)$.
So $f$ is within
$o(1)$ of $\mathbb E[\psi_s\mid S_{g(l)}]$, a bounded function of $S_{g(l)}$. $\square$

<a id="est-A2"></a>**Estimate `est-A2` (open).** For gauge invariant $\psi(W)$ with $|\psi|\le1$, uniformly in
$s\le s_l$ and
in the cutoff,
$$
  \mathbb E\operatorname{Var}(\psi\mid Z_l)\le a_l^{-1+2\delta}\sum_e\mathbb E|\nabla_e\psi|^2+o(1).
$$

<a id="lem-routes"></a>**Lemma `lem-routes`.** `est-A2` and `q-global` imply `est-S`.

*Proof.* At fixed $l$ choose $k$ so large that the simulation of $Z_l$ from $S_{g_k}$ and seeds, jointly with
the field, has error
at most $1/l$ in variation. Let $g(l)=g_k$ and let $Z'$ be the simulated averages. The seeds are independent
of the field, so
$\mathbb E\operatorname{Var}(\psi\mid S_g)\le\mathbb E\operatorname{Var}(\psi\mid Z')\le\mathbb
E\operatorname{Var}(\psi\mid Z_l)+C/l$.
$\square$

### Ergodic states

By [IV 134] the periodic limit is a mixture $\mathcal W=\int\mathcal W_\xi\,d\rho(\xi)$ of ergodic states.

<a id="lem-ergodic"></a>**Lemma `lem-ergodic`.** If (H1') holds for the periodic law, it holds for $\mathcal
W_\xi$ for $\rho$-almost every
$\xi$. More precisely, there is a probability space with fields for $X_0$ and the $S_g$ on which the columns of
$\mathcal W_\xi$ are represented isometrically by functions of $X_0$, and each of them is an $L^2$ limit of
functions of the $S_g$.

*Proof.* *The space.* Fix ultrafilters for the ordered limits. Bounded sequences of functions of the links
define a probability
space $(\Omega,P)$. Let $\mathfrak X$ and $\mathfrak S_g$ be the fields of the functions of $X_0$ and $S_g$.
Let $\mathcal P$ be a
countable set of bounded packets $H_{r,K}(X)$ of [IV 1540] in positive time. Their columns are dense for every
$\xi$ in a set of
full measure, since their distance from the loop products tends to zero with $r$ in the root norm. For
$F\in\mathcal P$ let
$f_F=\mathbb E[F\mid\mathfrak X]$.

*Invariant functions.* For a loop list $X$ let $D_X^+$ be the limit of the averages of $H_{r,K}(X)$ over $n$
translates in positive
time, with spacing $q\to\infty$, then $n\to\infty$, then $r\to\infty$. By [IV 1609] these averages converge in
$L^2$, and their joint law is
that of $\xi\mapsto\mathcal W_\xi(X)$ under $\rho$. Let $D_X^-$ be the same with negative times. The same
calculation gives
$\mathbb E|D^+_X-D^-_X|^2=0$. So write $D_X$.

*They are functions of the row.* The averages before the limits lie in fixed windows. The two sides are
independent given the two
reflecting rows, and by `p-face` the remote row can be dropped in the limits. For the real and imaginary parts
$D$ of $D_X$ this gives
$$
  \mathbb ED^2=\mathbb E\,D^+D^-=\mathbb E\big(\mathbb E[D\mid\mathfrak X]^2\big).
$$
So $D$ is $\mathfrak X$-measurable.

*Disintegration.* By (H1') there are bounded $h_{F,n}$, measurable for $\mathfrak S_{g_n}$, with $h_{F,n}\to
f_F$ in $L^2(P)$. Pass to
a subsequence with summable squared errors. Let $\mathfrak B$ be generated by the countably many functions
$D_X$, $F$, $\Theta F$, $f_F$,
$h_{F,n}$, for $X$ in a countable dense set of lists. Disintegrate $P$ on $\mathfrak B$ over the $D_X$. This
gives probabilities $P_\xi$ for
$\rho$-almost every $\xi$. Let $U$ be a Borel set of $\xi$ and $1_U$ the corresponding function of the $D_X$.
Since $1_U$ is
$\mathfrak X$-measurable, for $F,G\in\mathcal P$
$$
  \mathbb E[1_U(\Theta F)G]=\mathbb E[1_U\overline{f_F}f_G],\qquad
  \mathbb E[1_UF\bar c]=\mathbb E[1_Uf_F\bar c]\quad(c\ \mathfrak X\text{-measurable}).
$$
By [IV 1609] the left side of the first identity is $\int_U$ of the reflection form of $\mathcal W_\xi$. So
for almost every $\xi$ and all
$F,G\in\mathcal P$, $\mathbb E_\xi[\overline{f_F}f_G]$ is this form, and $f_F$ is the prediction of $F$ from
the row under $P_\xi$. So
$F\mapsto f_F$ extends to an isometry of the reflection space of $\mathcal W_\xi$ into $L^2(P_\xi)$. Finally
$\int\mathbb E_\xi|h_{F,n}-f_F|^2d\rho=\mathbb E|h_{F,n}-f_F|^2$ is summable in $n$. So $h_{F,n}\to f_F$ in
$L^2(P_\xi)$ for almost every
$\xi$. $\square$

The set of these $\xi$ has full measure, and it is dense because $\rho$ has full support. The lemma gives no
information for a
prescribed exceptional $\xi$.

### From (H1'') to (H1)

*Setting.* Use the space $(\Omega,P)$ of `lem-ergodic`. Time translations $\tau_s$ by compatible $s$ preserve
$P$. Let $\mathfrak F_\eta$ be generated by all bounded *compact* readings at times
$|t|<\eta$, and $\mathcal M_0$ the subfield of $\bigcap_\eta\mathfrak F_\eta$ of the functions $Y$ with
$\tau_sY\to Y$ in $L^2$ for $s\to0$.

<a id="lem-field"></a>**Lemma `lem-field`.** The predictions $f_F=\mathbb E[F\mid X_0]$ of the bounded compact
packets $F$ of
positive clearance are dense in $L^2(\mathcal M_0)$, and they lie in it.

*Proof.* By [recovery in the prescribed state](#av-selected) the functions $f_F$ are limits of bounded functions of microscopic links in layers whose widths decrease to zero, each in a bounded box. Hence $f_F$ is measurable for every $\mathfrak F_\eta$. For $s\ge0$ compatible one has
$$
                \mathbb E[\overline{f_F}\,\tau_s f_G]=\mathbb E[(\Theta F)\tau_s G].
$$
Indeed apply the Markov property with both faces at $s$ and then at zero. At each use the [one-face estimate](#p-face) removes the opposite row and the [displacement average](#av-selected) allows the change of preparation at the fixed time. With $F=G$ the right hand side is bounded and convex in $s$ on an interval about zero. Its second difference is a reflection square, translating both packets by half the base displacement. On a grid this bounds the first difference at zero by the oscillation times the step divided by a fixed fraction of the clearance. This proves second-norm continuity of $f_F$.

Conversely take $Y\in L^\infty(\mathcal M_0)$. Approximate $\tau_\eta Y,\tau_{-\eta}Y$ by bounded packets $G,G'$ at times in $(\eta/2,2\eta)$ and $(-2\eta,-\eta/2)$ with errors tending to zero. By the same face argument $\mathbb E[G'\overline G]$ equals the pairing of their row predictions. It tends to $\|Y\|^2$ and each original norm tends to $\|Y\|$. Thus both projection errors tend to zero and $f_G\to Y$ in second norm. This proves density. The displayed identity identifies the compressed positive time translations with the reflected heat. $\square$

<a id="q-loops"></a>**`q-loops` (archive, rechecked).** A *reading of
level $l$* is a scalar
measurement of $V_l$ made from
smeared loops in a ball of radius $\rho_l=l^Ca_l$, rounded to one of at most $a_l^{-C}$ values.

1. Multiplication by a function of a reading at time zero is in $M(O)$ for a double cone $O$ of size $C\rho_l$
  about it.
2. Use the kernel in (8) of the measured comparison below. For the indicated
   regions $E$ (a box, a ball or a box with a ball removed, times an interval)
   the required form is a randomised array $\widehat U_E$ drawn only from the
   rounded readings within $\rho_l$ of $E$, using at most $a_l^{-C}$ readings.
   With $\mathcal O$ all raw links at distance at least $3\rho_l$, the joint
   law of $(\widehat U_E,U_{\mathcal O})$ differs from that of
   $(U_E,U_{\mathcal O})$ by at most $C a_l$ in variation in the ordered
   upper limit. Thus a function of $U_E$ alone becomes a function of readings
   alone after averaging the kernel. For a table also depending on exterior
   coordinates those coordinates are retained unchanged.

Source: (8) of [the measured comparison](../Archive/02-Reconstruction/YM4_Measured_RG.md#a-kernel-on-the-microscopic-observations). It is stated there
for a fixed box. The number of links does not matter, and a cube of side $L_l$ costs a factor $e^{Cl}$. *Rounding:*
the readings are first
averaged with independent smooth noise of size $l^{-C}$. So $h'$ changes by at most $l^C$ times
the sum of the changes of the readings. There are at most $a_l^{-C}$ readings. Cut them off at a power of
$a_l^{-1}$, by their second moments, and round them to
a power of $a_l$. The construction has to allow loops with a large constant $\Lambda_*$, see below. This is a
choice of the
class of loops.

*Recheck.* I have rechecked the steps (4)–(8) there. The measured field $D$ agrees with the adjoint links of
$V_l$ up to rare flags. Two samples with the same $D$ are
exchanged inside one of $n=l^{5/4}$ shells. All shells fail with probability at most $2^n(8l^{-2})^{n/2}$,
plus $l^{2n}e^{-cl^{3/2}}$ and $l^{-cNn}$. The
exchange of one link costs $e^{-cl^{5/4}}$, and there are $e^{Cl}$ links. The remaining central factor is a
gauge change, since $E$ is simply connected.

*Recheck of (3) there: a flag has probability at most $l^{-A}$.* I have gone through the three notes behind it.

* [Quadratic readings](../Archive/02-Reconstruction/YM4_Weak_Wilson_Readings.md): the variance of the averaged
  readings is at most $\gamma^{-3}(B^{-1}+j^2B_*^{-3})$, which needs $B_*>j^{2/3}$. The pairings sum to
  $\gamma^{-3}B^{-1}$, and the Taylor error is $B^Cj^{-1/2}$. The choices $\gamma=B^{-1/20}$,
  $\epsilon=\gamma^{1/200}$ make all errors small.
* [Frames](../Archive/02-Reconstruction/YM4_Measured_Frames.md): at most $b^\nu$ sites of a block are bad, by
  separated events. The isoperimetric inequality leaves a component with all but $Cb^{3\nu/2}$ sites, and the
  time averages have the error $b^{-3/2+\nu}$.
* [Transport](../Archive/02-Reconstruction/YM4_Measured_Transport.md): the averaging has the weights
  $\|w\|_1=B$, $\|w\|_2\le CB^{-1}$, so by `q-sums` each jump gains $B^{-1/4}$. The normaliser of
  $\operatorname{ad}\mathfrak g$ in $O(d)$ is $\pm\operatorname{Aut}\mathfrak g$. The outer class is found
  from invariant tensors, by averages over separated boxes.

*The measurement in the cyclic sector.* For a fixed native polygon choose a compact Gevrey approximate identity $k$ with $|\widehat k|$ bounded below on a prescribed unit energy interval. The [block identity of IV, Section 9.5](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1300) gives its positive-time column on this interval by applying the bounded multiplier $e^{-tE}/\widehat k(E)$ there to $\Phi_C(k)\Omega$. The cyclic sector reduces the time translations. Sum the intervals at $t>0$. This proves membership there before taking limits of staircase averages.

For a fixed small measurement template the unprojected row calculation can compare a time translate of its **entire** auxiliary divisor by using [IV, Proposition M.6(iii)](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2425) on a small comparison cube of fixed sufficiently large terminal counts. Use the stop of bounded template size. The contractible path has divided expectation bounded away from zero uniformly for sufficiently fine templates. At a fixed restart depth a sufficiently small time displacement has identical retained roundings. The divided expectations therefore agree in the limit by part (i), and the bare expectations are identical by translation. Thus the ratio of divisors tends to one. On changing periods apply part (ii) to the fine tail, then part (i) to the remaining finite list of factors. This is the comparison used before removing the time separation in [the manuscript](../YM4_Factoriality.tex).

In [the multiplication argument](../Archive/02-Reconstruction/YM4_Sharp_Multiplication.md) it suffices to use bounded local columns translated into the opposite half with the strict margin of [IV, (9.10)](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1382). They are total by the spectrum condition and global cyclicity. The [reducing lift (9.13)](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1456) commutes with the near-row clips. The heat bound $\|M_Y j e^{-sH}\|\le\exp(Cs^{-12})$ gives bounded $M_Y j\widehat k(H)$ for a compact Gevrey density with Fourier decay $\exp(-c|E|^\beta)$, $\beta>12/13$. First use this fixed smearing on the total columns with a spare time margin. Then remove the smearing on a fixed positive heat range. This gives the graph equality on the heat core without using a lift of the entire wedge.

*Recheck of the averaged loops.* These are two notes in `continuum_limit`.

* `AVERAGED_WILSON_PATHS.md`: the occupation moment (3) follows from the recursion (5), since
  $\gamma=\frac{13}{25}<\sigma=\frac{27}{50}$. The alternating sum at a join decays like $l^{-27/40}$. The
  boxes have $n_x=l^{0.55}$, $n_\perp=l^{0.14}$. So $n_x^{-1}$ and $n_\perp^{-4}\log l$ are at most
  $l^{-\sigma}$, and the volume $l^{0.97}$ times a logarithm is less than the strength. At a corner the
  exponent
  is $1-\sigma+\gamma=\frac{49}{50}<1$, which is integrable over the two heights.
* `WILSON_VACUUM_TIME_ZERO.md`: the second moments are bounded down to time zero on the average over the
  paths, in every ergodic state. The smearing in real time needs $\exp(Cj^{4/5}\log j)$ on the energy block
  $j$, which Gevrey densities allow.
* In the heat bound of the sharp multiplication the stop is $a_J\sim w^2$. This gives $w^{-8}$ sites and
  $w^{-2}$ pieces, so $w^{-12}$ is enough.

*Recheck of the estimates behind them.*

* `MICROSCOPIC_WILSON_LOCALISATION.md` in `continuum_limit`: the lower bound $X_j\ge cj/(\log j)^A$ compares
  one pressure difference in two ways. Both have the leading term $\frac D2(1-L^{-8})\log(\cdot)$. This uses
  that four returns nearly commute up to $\delta$ with probability $\delta^{2D}$, up to logarithms. The
  induction for it needs $D-h\ge2z$ for a centraliser of dimension $h$ with a centre of dimension $z$, which
  holds.
* [Reflected intervals](../Archive/02-Reconstruction/YM4_Reflected_Wilson_Intervals.md): with $n_\parallel=j^{0.71}$, $n_\perp=j^{0.18}$ and $D=j^{0.36}$ the costs are $j^{0.90}$, $j^{0.89}$ and $j^{0.53}$, all less than the strength. The errors per interval are at most $j^{-0.7}$. The joins give $j^{-0.735}$. So the fourth moment is bounded for $N\le j^{0.69}$ starting intervals.
* [The sharp row](YM4_Sharp_Row.md) uses Cauchy–Schwarz for traces to bound the mixed-time kernel by the two equal-time bounds. Two independent paths do not meet almost surely. At a contact the Lipschitz bound gives an interval of length at least $c a_j$ of close approaches at every sufficiently fine level. This would force the occupation sum to dominate $c\sum_j(1+j)^{-\sigma}=\infty$, contradicting its finite exponential moment. The incident perpendicular arms can meet only at equal endpoint heights, a null event.
* [Polygons on a row](../Archive/02-Reconstruction/YM4_Polygon_Rows.md): the heat bound $\exp(Cw^{-12})$ and
  the real-space argument are those of the square. They hold for every character and every polygon with strict
  chord room.

*Choice of the loops.* The readings use a finite list of polygons for each group, up to scaling and small
displacements. Let $\Lambda_*$ be larger than twice their chord constants. Then all of them have strict chord
room, and [invariant contacts](../Archive/02-Reconstruction/YM4_Invariant_Contacts.md) is not needed.

*Recheck of three statements used in the last two notes.*

* [The passage to one face](../Archive/10-Time-faces/YM4_Remote_Face.md), (1)–(8) and (11)–(13). The entropy of two
  independent halves relative to the free product is at most $2(\log Z_{N-n}-\log Z_N)\le C(n/N)S^3$, since
  $\log Z_i$ is convex and at most $CS^3$. This is $O(S^2)$, and there are $cS^3$ cells. So the mean of a reading
  is bounded by its chessboard norm. The differences in time then satisfy factorial bounds, and the two laws agree
  by analyticity. The map for (12) contracts the oscillation by $1-c/C$. The factorial bounds are quoted for
  readings that depend on the cutoff. The proof in the infinite-volume paper uses only their supremum and support.
* [The selector interpolation](../Archive/04-Wilson-RG/YM4_Fixed_Vector_RG.md), (2). The norm of the second factor is
  interpolated between the lengths $S/2-D$ and $S/2$ with the reciprocal exponent $u/S$. The weight of the first
  end is $b/D$, which tends to zero, and the second end is the denominator.
* [The comparison of the divisions](../Archive/02-Reconstruction/YM4_Polygon_Lengths.md#divisions-before-cutting). The
  logarithm of the ratio is a combination of the length and the number of corners. Two squares of different sides
  determine both coefficients. One bound uses the strictly positive reflected pairs of small squares, the other
  the comparison with the native factors in the infinite-volume paper.

<a id="lem-physical"></a>**Lemma `lem-physical`.** The columns of all bounded compact packets of positive
clearance lie in the physical space, generated by the loops.

*Proof.* Let $F$ be such a packet, $|F|\le1$, and $F'_l$ the function of readings in 2 of `q-loops`. The
readings have positive times for large $l$. By 1 the
vector of $F'_l$ is obtained from the vacuum by the semigroup and multiplications, so it is physical. Its norm
is at most one. For every bounded packet $G$ of
positive clearance $\mathbb E[(\Theta G)F'_l]\to\mathbb E[(\Theta G)F]$. So the vectors converge weakly, and
the physical space is closed. $\square$

<a id="lem-comm"></a>**Lemma `lem-comm`.** Let $p$ be a bounded operator that commutes with $M_R$ and with
$M_R'$, or more generally with every $M(O)$ for a double cone $O$
based at time zero inside or outside the ball. Let $f\in L^\infty(\mathcal M_0)$. Suppose that there are
functions $h_l$, $|h_l|\le1$, with $\|h_l-f\|_2\to0$ of the following kind.
Each $h_l$ is a function of at most $a_l^{-C}$ readings of level $l$, in a layer $|t|\le\eta_l$ and at
distance at least $g_l/2$ from the sphere. Here $g_l\ge l^2\eta_l$ and
$\eta_l\ge l\rho_l$. Then $p$ commutes with multiplication by $f$ on the physical space $L^2(\mathcal M_0)$.
No decay in space and no mass gap is used.

*Proof.* Let $\|p\|\le1$, and let $W_l$ be the operator of the history $h_l$ on the time interval
$[-\eta,\eta]$, $\eta=2\eta_l$. It is a contraction. For
physical vectors $\phi,\psi$, $\langle\phi,W_l\psi\rangle=\mathbb
E[\overline{\tau_{-\eta}\phi}\,h_l\,\tau_\eta\psi]$. This tends to
$\langle\phi,f\psi\rangle$.

*The function.* For $z=s+iy$ let $\Phi_l(z)$ be the matrix element between $T_\beta\phi$ and $T_\beta\psi$,
$\|\phi\|=\|\psi\|=1$, of the word $W_l$ with $U(s)pU(-s)$
inserted at the Euclidean time $y$, $|y|<\beta$. Between the times of the readings it is analytic in $z$. For
$|s|<g_l/4$ the translate of a reading by $-s$ is in an $M(O)$
inside or outside, by 1 of `q-loops`. So the reading commutes with $U(s)pU(-s)$. The pieces agree on the lines
through the times of the readings, and $\Phi_l$ is
analytic for $|s|<g_l/4$, $|y|<\beta$.

*Bounds.* For $|y|>\eta$ the insertion is outside the history, and $|\Phi_l|\le1$. For $|y|\le\eta$ sum over
the outcomes of the readings after $y$. For each of them the two parts of
the word are contractions. The logarithm of the number of outcomes is at most $a_l^{-C'}$. So
$v=\log^+|\Phi_l|\le a_l^{-C'}$, and $v=0$ for $|y|>\eta$.

*Across the layer.* Let $D$ be a large constant. If $v(z_0)>M\ge1$, then $v>2M$ at some point within $D\eta$
of $z_0$. Otherwise the mean of the subharmonic function
$v$ over the disc of radius $D\eta$ about $z_0$ would be at most $CM/D<M$. Repeat this with $M=1,2,4,\dots$
After $Cl$ steps the bound $a_l^{-C'}$ is violated. The steps
cover a distance of at most $Cl\eta\le Cl^{-1}g_l$. So $|\Phi_l|\le e$ for $|z|<g_l/8$ and large $l$. By
Cauchy's estimate
$$
  |\Phi_l(2i\eta)-\Phi_l(-2i\eta)|\le C\eta/g_l\to0 .
$$

*The limit.* In $\Phi_l(2i\eta)$ the insertion is after the whole history. It is $\langle\phi_l,W_l\,T_\eta
p\,T_{\beta-2\eta}\psi\rangle$ with
$\phi_l=T_{\beta-\eta}\phi$. Since $T_\eta\to1$ strongly and the $W_l$ are contractions that converge weakly,
it tends to $\langle T_\beta\phi,f\,p\,T_\beta\psi\rangle$. In the same way
$\Phi_l(-2i\eta)\to\langle T_\beta\phi,p\,f\,T_\beta\psi\rangle$. Such vectors are dense. $\square$

*Check.* The layer costs $\eta$ times the number of doublings, which is the logarithm of the logarithm of the
number of outcomes. So a box of side $a_l^{-C}$ costs the factor $l$. The gap is
wider than the layer by a larger power of $l$. Without any bound on the box the argument fails.

<a id="lem-germ"></a>**Proposition `lem-germ`.** (H1'') and `q-loops` imply (H1), for the ergodic states of
`lem-ergodic`.

*Proof.* By `lem-field` and `lem-physical` the physical space is $L^2(\mathcal M_0)$. Let $f=\mathbb E[F\mid
X_0]$ for a bounded compact packet $F$, $|F|\le1$. By (H1'') there are functions
$h_k$ of $\mathcal Y_k$, $|h_k|\le1$, with $\|h_k-f\|\to0$. The field $V_l$, $l=l(k)$, is computed from the
microscopic links within $l^{63}a_l$ and from independent variables,
by `p-forward` 1. Average over the latter. Since $f$ is a function of the microscopic field, this does not
increase the distance. So let $h_k$ be a function of microscopic links
inside and outside the ball. Here use the kernel form (8) cited in `q-loops`,
since a comparison of products of separated functions alone would not suffice.
Let $w_l$ bound the time support of the two raw regions after localisation and
take a lattice time $t\ge w_l+4\rho_l$ tending to zero. Denote the two arrays by
$A,B$, the displaced row by $Z$, and the reading inputs by $D_A,D_B$.
At fixed $l$ and finite cutoff form
$$
       h'_k(D_A,D_B)=\int h_k(a,b)\,
               K_A(D_A,da)K_B(D_B,db)
$$
with independent kernel draws. In the squared error against $(\tau_t f)(Z)$,
replace $A$ first keeping $B,Z$, and then $B$ keeping $D_A,Z$ and the
independent randomisation for $A$. The latter inputs use only the enlarged
first region, which lies beyond the required margin from the second one.
Apply the variation bound to the bounded squared loss, then Jensen to
the two draws. Including the rounding cost of `q-loops` gives
$$
   \|h'_k-\tau_t f\|_2^2\le\|h_k-\tau_t f\|_2^2+C a_l
$$
in the ordered upper limit. At fixed $l$ one can take a convergent subnet of
the bounded table values on the finite rounded alphabet. Use the same joint
realisation as in `lem-field` before sending $k$ to infinity. Translation
continuity gives $\|h'_k-f\|_2\to0$.

If $C_0$ in the definition of $l(k)$ is large, $g_k\ge l^2\eta_l$ with $\eta_l=l^Ca_l$ the width of the layer
after these enlargements. So `lem-comm` applies, and every $p\in Z(M_R)$ commutes with multiplication by
$f$. Let $\mathcal A$ be the von Neumann algebra generated by these multiplications, for all $F$. It is
abelian and commutes with $Z(M_R)$. The vacuum is the constant function, and
$\mathcal A\Omega$ contains all $f$. They are dense by `lem-field`. This is (H1).

*Ergodic states.* As in `lem-ergodic`, for almost every $\xi$ a subsequence of $h'_k$ converges to $f$ in
$L^2(P_\xi)$, and the formula for $\langle\phi,W\psi\rangle$ holds for $P_\xi$ with $\phi,\psi$ from a
countable dense set. This holds for countably many $F$ at once. The rest of the argument is then carried out
in the physical space of $\mathcal W_\xi$. $\square$

[IV 134]: ../../../Yang%20Mills%204/continuum_limit/INFINITE_VOLUME.tex#L134
[IV 1540]: ../../../Yang%20Mills%204/continuum_limit/INFINITE_VOLUME.tex#L1540
[IV 1609]: ../../../Yang%20Mills%204/continuum_limit/INFINITE_VOLUME.tex#L1609

## General lemmas

These lemmas are proved. They say nothing about the Wilson field until their hypotheses are verified.

<a id="lem-clusters"></a>**Lemma `lem-clusters`.** Let $\omega_j$ be all variables in a ball about the $j$th
cluster, and $x_r$ the variables outside the balls. Suppose that the $\omega_j$ are independent given
$x_r$, that the marginal of $x_r$ has Poincaré constant at most $\kappa_r$, and that the covariance of
$\partial_{x_r}S$ given $x_r$ has norm at most $\Lambda$, where $S$ is the potential. Then
$$
  \operatorname{Var}u\le2\kappa_r\,\mathbb E|\partial_{x_r}u|^2
     +(1+2\kappa_r\Lambda)\sum_j\mathbb E\operatorname{Var}(u\mid x_r,\omega_{\ne j}).
$$

*Proof.* Let $v=\mathbb E[u\mid x_r]$. Then
$\operatorname{Var}u=\mathbb E\operatorname{Var}(u\mid x_r)+\operatorname{Var}v$. The first term is at most
the sum over $j$ by independence. For the second,
$\partial v=\mathbb E[\partial_{x_r}u\mid x_r]-\operatorname{Cov}(u,\partial_{x_r}S\mid x_r)$. $\square$

<a id="lem-buffer"></a>**Lemma `lem-buffer`.** Let $S_1,S_2$ be potentials for the regular variables of a
ball, with different cores. Suppose $S_i''\ge\lambda$, that the rows of $S_i''$ decay exponentially with
sum at most $\Lambda_0$, and that $\nabla(S_1-S_2)$ is supported near the core with norm at most $D$. Then
for some $\mu\ge c\min(1,\lambda/\Lambda_0)$ the two laws have a coupling with
$$
  \Big(\mathbb E\sum_ee^{2\mu\,{\rm dist}(e,{\rm core})}|y_e-y'_e|^2\Big)^{1/2}\le CD/\lambda .
$$

*Proof.* Run the Langevin dynamics of both potentials with the same noise. The difference satisfies
$\dot d=-Hd-\nabla(S_1-S_2)$ with $H\ge\lambda$. The weight changes $H$ by at most $\lambda/2$. $\square$

<a id="lem-energy"></a>**Lemma `lem-energy`.** Let $S(V)=-\log\int e^{-\Psi(u,V)}du$, with
$\Psi_{uu}\ge c>0$ on a convex domain of $u$ that does not depend on $V$. For a direction $h$ let $\phi$
solve $-\Delta\phi+\nabla\Psi\cdot\nabla\phi=h\cdot\Psi_V-\mathbb E[h\cdot\Psi_V]$ with Neumann
conditions, and let $\eta=-\nabla\phi$. Then $\eta$ carries the law of $u$ at $V$ to that at $V+th$ to
first order, and
$$
  S''(V)[h,h]=\mathbb E\big[\Psi''[(\eta,h),(\eta,h)]+|\nabla\eta|^2\big]+\beta,\qquad\beta\ge0 .
$$

*Proof.* Let $g=h\cdot\Psi_V$. For every $G$ the derivative of its mean along $h$ is
$-\operatorname{Cov}(G,g)=\mathbb E\,\nabla G\cdot\eta$. Integration by parts gives
$\operatorname{Var}g=-\mathbb E\,\eta\cdot\nabla g=\mathbb E[|\nabla\eta|^2+\Psi_{uu}[\eta,\eta]]+\beta$,
where $\beta$ is the integral of the second fundamental form of the boundary on $\eta$. So the right side
equals $\mathbb E\Psi_{VV}[h,h]-\operatorname{Var}g=S''(V)[h,h]$. $\square$

<a id="lem-likelihood"></a>**Lemma `lem-likelihood`.** Let $O$ be data on scales finer than $V_{i+1}$, and
$T_i=-\log P(O\mid V_i)$. Let $\Psi=S_{i+1}(U)+{\rm chord}(U,V)$ be the joint potential of $U=V_{i+1}$ and
$V=V_i$. If $\Psi+T_{i+1}$ satisfies the hypothesis of `lem-energy`, then
$$
  (S_i+T_i)''[h,h]\ge\mathbb E\Big[\min_\eta(\Psi+T_{i+1})''[(\eta,h),(\eta,h)]\,\Big|\,O,V\Big].
$$

*Proof.* Up to a constant $S_i+T_i=-\log\int e^{-\Psi-T_{i+1}}dU$. Apply `lem-energy`. $\square$

So data on finer scales do not make the potential less convex, except through the curvature terms in
$\Psi''$.

<a id="lem-information"></a>**Lemma `lem-information`.** Give $V_i$ outside a ball of radius $r_i$, with
$r_{i-1}>r_i$. In this lemma the smaller index is the finer mesh. Write $V_i^{\rm in},V_i^{\rm out}$ for the
two parts, and $E_j$ for all $V_k^{\rm out}$ with $k<j$. If the fields form a Markov chain, then
$$
  I(V_j^{\rm in};E_j\mid V_j^{\rm out})
     \le\sum_{i\le j}I(V_i^{\rm in};V_{i-1}^{\rm out}\mid V_i^{\rm out}).
$$

*Proof.* By the chain rule the left side is $I(V_j^{\rm in};V_{j-1}^{\rm out}\mid V_j^{\rm out})$ plus
$I(V_j^{\rm in};E_{j-1}\mid V_j^{\rm out},V_{j-1}^{\rm out})$. The second term is at most
$$
  I(V_j,V_{j-1}^{\rm in};E_{j-1}\mid V_{j-1}^{\rm out})
    =I(V_{j-1}^{\rm in};E_{j-1}\mid V_{j-1}^{\rm out})+I(V_j;E_{j-1}\mid V_{j-1}),
$$
and the last term vanishes by the Markov property. Iterate. $\square$

<a id="lem-hardy"></a>**Lemma `lem-hardy`.** Let $H$ be the whole row, or the row outside a tube of width $g$
about the sphere, and $d(x)$ the distance from $H$. Let $F$ satisfy $|F|\le C\rho\,d^{-2}$ up to a height
$h$, and in the second case $|F|\le C\rho g^{-2}$ within distance $g$ of the tube. If $\eta$ vanishes on
$H$, then $\int|F||\eta|^2\le C\rho\int|\nabla\eta|^2$, with $C$ independent of $h/a_q$ for the finest
mesh $a_q$.

*Proof.* If $H$ is the whole row, use $\int_0^\infty t^{-2}|\eta|^2dt\le4\int_0^\infty|\partial_t\eta|^2dt$
on lines in the time direction. In the second case every ball centred on $H$ contains a fixed fraction of
capacity of $H$, also for exponents $p<2$, since $H$ has codimension one. Then
$\int d^{-2}|\eta|^2\le C\int|\nabla\eta|^2$ by Poincaré's inequality on Whitney cubes and the maximal
function. $\square$

<a id="lem-interpolate"></a>**Lemma `lem-interpolate`.** Let $Z_t=U+te+K^{-1/2}\zeta$ with a standard Gaussian
$\zeta$ independent of $(U,e,\psi)$. Let $\psi_t=\mathbb E[\psi\mid Z_t]$ and
$D(t)=\mathbb E\operatorname{Var}(\psi\mid Z_t)$. Then
$$
  D'(t)=-2\,\mathbb E\big[\nabla\psi_t\cdot\operatorname{Cov}(\psi,e\mid Z_t)\big],\qquad
  \nabla\psi_t=K\operatorname{Cov}(\psi,U+te\mid Z_t).
$$
If $\|\operatorname{Cov}(U+te\mid Z_t)\|\,\|\operatorname{Cov}(e\mid Z_t)\|\le\Lambda^2$ for all $t$, then
$D(1)\le e^{2K\Lambda}D(0)$.

*Proof.* Let $\varphi$ be the density of $K^{-1/2}\zeta$, $p_t(z)=\mathbb E\varphi(z-U-te)$ and
$h_t(z)=\mathbb E\,\psi\varphi(z-U-te)$. Then $\psi_t=h_t/p_t$,
$\partial_tp_t=-\nabla\cdot\mathbb E[e\varphi]$ and $\partial_th_t=-\nabla\cdot\mathbb E[\psi e\varphi]$.
Differentiate $\int h_t^2/p_t$ and integrate by parts. The second formula follows from
$\nabla\varphi(y)=-Ky\varphi(y)$. The bound follows by Cauchy–Schwarz and Gronwall. $\square$

## The direct argument in the tube

*One level as data.* Let $k$ be a large index, $g=g_k=(\log k)^2a_k$ and $l=l(k)=k+\lceil C_0\log k\rceil$
with a large $C_0$. So $g$ is a large power of $l$ times $a_l$. Let $Y$ be the field of
`q-recovery` at the level $l$, that is $V_l$ on the levels $|t|\le m=\lceil l^{34}\rceil$ in a box of side
$a_l^{-C}$. Let $\mathcal Y_k$ be the part of $Y$ at distance at least $g$ from
the sphere. The rest of $Y$ is the tube. The statement to be proved is
$$
  \lim_{k\to\infty}\big\|f-\mathbb E[F\mid\mathcal Y_k]\big\|=0\quad\text{for every bounded compact packet
  }F,\ f=\mathbb E[F\mid X_0]. \tag{H1''}
$$
No scales finer than $a_l$ occur in the data, and the layer is thin compared with $g$. By `lem-germ` this is
enough for (H1).

The tube has $M\le Cg^{-2}$ cells $A_1,\dots,A_M$ of diameter $Cg$. Let $T_{<j}$ be the links of $V_l$ in the
cells before
$A_j$, and $\mathcal D_j=(\mathcal Y_k,T_{<j})$. The increments of the martingale add up exactly:
$$
  \|\mathbb E[F\mid Y]\|^2-\|\mathbb E[F\mid\mathcal Y_k]\|^2
    =\sum_{j\le M}\mathbb E\big|\mathbb E[F\mid\mathcal D_j,T_{A_j}]-\mathbb E[F\mid\mathcal D_j]\big|^2 .
$$
So it is enough that a cell has a *squared* influence of less than $g^2$ on $F$. If the influence decays like
$r^{-\kappa}$, this holds for $\kappa>1$.

<a id="lem-chain"></a>**Lemma `lem-chain`.** Let $X_0,\dots,X_n$ be the fields on nested surfaces and $C_i$
the data between $X_i$ and $X_{i+1}$, so that the
chain is Markov given the surfaces. Let $\phi$ be a function of the interior of the first surface with
$|\phi|\le1$. Let $v$ be the influence of the
exterior of the last surface on $\phi$ given $\mathcal D$, as in `lem-double`. Take two copies of the chain
that are independent given $\mathcal D$. Then
$$
  v^2\le4\,\mathbb E\Big[\prod_i\sigma_i^2\,\Big|\,\mathcal
  D\Big],\qquad\sigma_i=\Big|\frac{A_i-B_i}{A_i+B_i}\Big|\le1 .
$$
Here $A_i=w_i(x,c,y)w_i(x',c,y')$ and $B_i=w_i(x,c,y')w_i(x',c,y)$ for the states $(x,x')$ and $(y,y')$ of the
copies. The function $w_i$ is the density of the
law of $(X_i,C_i,X_{i+1})$ relative to the law in which $X_i$ and $X_{i+1}$ are independent given $C_i$.

*Proof.* Let $g=\mathbb E[\phi\mid\mathcal D,\Sigma]-\mathbb E[\phi\mid\mathcal D]$. Then
$v^2=\operatorname{Cov}(\phi,g\mid\mathcal D)=\frac12\mathbb E[(\phi_1-\phi_2)(g_1-g_2)\mid\mathcal D]$ for
the two copies. Condition on the unordered pairs of states
at every position. The relative orientations of successive pairs are then independent, with means
$(A_i-B_i)/(A_i+B_i)$, since all other factors of
the density cancel. This is the identity behind (5) of
[the sparse decay note](../Archive/03-Conditional-prediction/YM4_Sparse_Conditional_Decay.md#an-identity-for-two-paths-with-common-observations). So
$$
  v^2\le\tfrac12\mathbb E\Big[\prod_i\sigma_i\,|\phi_1-\phi_2|\,|g_1-g_2|\,\Big|\,\mathcal D\Big]
     \le\tfrac12\cdot2\Big(\mathbb E\Big[\prod_i\sigma_i^2\,\Big|\,\mathcal D\Big]\Big)^{1/2}(2v^2)^{1/2}.
  \qquad\square
$$

The lemma is symmetric in the inside and the outside. So $v$ can also be the influence of the interior of the
first surface on a
function $F$ of the exterior of the last one.

Fix $A_j$. Use radii $r_i=b^ir_0$, $b=k^{\delta'}$, from $r_0=k^Cg$ to $a_k^\alpha$, with $\alpha>0$
small. At fixed cutoff first localise the forward computation in `p-forward` 1, using the same local
rules for the entire array of observations. Charge the probability of any change once. Indeed the
squared influence is a difference of two infima of mean squared errors over predictors bounded by
one. Each infimum changes by at most four times the probability of a change under the coupling.
Even after summation over the cells this costs $e^{-cl^{3/2}+O(l)}$ for a region of bounded physical size.

Use shells $X_i$ of **microscopic** links and independent random seeds containing the stencils
crossing the cuts, of width $k^{C'}a_l\ll r_0$. Assign every datum to one interval or end region,
including its incident shells, and denote the interval observations by $C_i$. With localised rules,
the Wilson plaquette density and the seed law factor over the regions given these shells. Hence
the chain used below is exact. This requires the endpoint observable to be supported beyond the
last shell. The same argument does not make a shell of reached links a Markov separator.

<a id="est-R"></a>**Estimate `est-R` with exponent $\kappa$ (see `lem-ring`).** For
every $q_0$ and large $k$, $|w_i-1|\le b^{-\kappa}$ off an event of probability $k^{-q_0}$, under the law of
$(X_i,C_i,X_{i+1})$ and
under the law in which $X_i$ and $X_{i+1}$ are independent given $C_i$.

<a id="lem-tube"></a>**Lemma `lem-tube`.** If `est-R` holds with an exponent $\kappa>1$ and the
single-path bound of `lem-count` holds for these localised observations, then (H1'') holds.

*Proof.* By `q-recovery` $\|f-\mathbb E[F\mid Y]\|\to0$. So it is enough that the sum above tends to zero.
By `lem-count`, for every $q$ the probability that at each position of a set $J$ one of the four ratios
in $A_i,B_i$ is bad is at most $k^{-q|J|}$. On good rings $\sigma_i\le Cb^{-\kappa}$. So
for $\kappa'<\kappa$ and $n$
rings `lem-chain` gives
$$
  \mathbb E\big|\mathbb E[F\mid\mathcal D_j,T_{A_j}]-\mathbb E[F\mid\mathcal D_j]\big|^2\le4\,\mathbb
  E\prod_i\sigma_i^2
    \le4(Cb^{-2\kappa}+Ck^{-q})^n\le b^{-2\kappa'n} .
$$
Here $b^n\ge b^{-1}a_k^\alpha/r_0$. The sum over $M\le Cg^{-2}$ cells is at most
$k^Ca_k^{2\kappa'(1-\alpha)-2}$. It tends to zero if $\kappa'(1-\alpha)>1$. $\square$

Bad rings need only be rare in a power of $k$ here, because the influences are averaged. No norm of a
covariance is needed, no
convexity of the layer, and no averages of the row.

*Checks.* In an abelian theory the lemma must fail, since there the variance decays only like $1/k^2$ or
slower. Indeed the relative gauge
rotation of the two sides is not fixed by the data in the rings, and `est-R` is false. In the non-abelian
theory the curvatures on the two
sides fix it. This is contained in `q-decay`. If one revealed the whole row in this way, there would be
$g^{-3}$ cells and the sum would still tend
to zero for $\kappa>\frac32$. This cannot be true, since the variance of $f$ is of order one. There `est-R`
fails at the edge of the revealed
region. In the tube the row is held on both sides up to the distance $g\ll r_i$, so there is no such edge.

### Averages near the sphere as data

The argument uses spatial averages of the microscopic row. This permits the use of the Wilson plaquette integral in every annulus, including those which occur in the induction. The reached fields enter twice, in the comparison on a small graph and in recovering the prediction of a packet from a compact region. In particular the Markov property below is never asserted for the reached fields.

*Scales.* Let $K$ be the cutoff index and $a_j$ the mesh at index $j$. Choose $i=j_0<\dots<j_n=K$ and put $b_j=j^\delta$. Start at the fine end from the quotient links $Z_K=\pi U|_{t=0}$, including also the full plaquette products when completing the microscopic row. Use the schedule of the [spatial recursion](../Archive/06-Spatial-reconstruction/YM4_Spatial_Global.md), including a jump from the grid $k$ with $g_k=(1+\log k)^2a_k$. Its ratio is between $k^{\Gamma\delta}$ and $Ck^{(\Gamma+2)\delta}$ for a sufficiently large fixed $\Gamma$. The other ratios are comparable to $b_j$. One can fit the endpoints by distributing the rounding over adjacent jumps. We take $K\to\infty$ with $k$ fixed and then $k\to\infty$ with $i$ fixed. For the spatial estimate alone one can also omit the exceptional jump. All powers in the estimates are fixed before taking $\delta$ small.

<a id="av-frame"></a>**Spatial frames.** Put $H=\operatorname{Ad}G\subset O(d)$ in the invariant metric of the Lie algebra. Keeping frames in $H$ will allow observations at adjacent resolutions to share vertices. We describe the modification of [(2)–(8) of the global estimate](../Archive/06-Spatial-reconstruction/YM4_Spatial_Global.md). No claim about the gauge group being the full orthogonal group is needed.

Fix a finite list of real tensors $T$ whose simultaneous stabiliser in $O(d)$ is $H$, acting on every index. To see existence, for any point outside $H$ approximate a continuous right $H$-invariant function separating it from one by matrix polynomials, and average the polynomials on the right over $H$. Each averaged monomial is a matrix coefficient of a tensor power with an $H$-fixed vector. The common stabiliser is therefore $H$. A finite list suffices by finite generation of the ideal of their stabiliser equations in the matrix entries. Use the direct sum norm.

In a spatial block $Q$ take the spectral frame $P_x$ and cutoff $r_Q$ of the global estimate. When $r_Q>0$, put
$$
          C_Q=|Q|^{-1}\sum_{x\in Q} (P_x^t)^{\otimes}T .
$$
Multiply $r_Q$ by a smooth scalar cutoff equal to one in a small tube of the orbit of $T$ and zero off a slightly larger tube on which nearest projection is unique. For the projected tensor choose $D_Q\in O(d)$ taking $T$ to it, and use $P_xD_Q$ instead of $P_x$. The ambiguity is right multiplication by $H$. A change of the initial basis acts on $C_Q$ by its inverse, and an input site change fixes every tensor in the sum. Thus these corrected frames are independent of the initial basis up to right $H$. At zero cutoff all incident output links are zero. In the face sum use a map which is nearest projection to $H$ on a fixed smaller tube and tapers this projection to zero inside a larger tube, vanishing outside. Use the Frobenius metric. This is Lipschitz, equivariant for left and right multiplication by $H$, and respects transpose. The links are contractions, each a scalar times an element of $H$.

Here are the estimates needed for the modification.

* If the two low spaces are close, identify the uncorrected frames by polar overlap as in (3). The two tensors then differ by at most $b^C\max D_e$, by the resolvent bound in (4) and boundedness of the low basis in (6). The quotient map $O(d)\to O(d)T$ has uniformly Lipschitz local sections on a finite cover. Thus the corrected frames can be compared by a change in $H$ with this same bound, using the closest $H$ element to the corrected overlap when it is close to $H$. A cutoff vanishing on one side costs at most the Lipschitz change of that cutoff. If the discrepancy is larger than $c b^{-C}$ use the diameter. This proves (4) with a possibly larger fixed power.
* In a common regular frame orient the first low basis by its positive mean as in (6). There $|Q|^{-1}\sum|P_x-1|^2\le C\mathcal E/b$, by the block Poincaré estimate in that proof. Its mean minus one is $O(\mathcal E/b)$ by the mean square normalisation and symmetry. The same estimates hold in the aligned second frame by the overlap normalisation. Taylor expansion on bounded matrices gives $C_Q=T+O(\mathcal E/b)$. Thus the local sections can be taken within $O(\mathcal E/b)$ of one and the new frame changes have zero first variation at the trivial pair. In (6) the first variation of the face projection is orthogonal projection on $\mathfrak h$. On scalar multiples of $H$ the normal component of $\operatorname{skew} W$ costs at most $C e(W)^2$, by Taylor expansion at one and compactness elsewhere. It is absorbed in $C\mathcal E/b$. This proves (6), including the sparse-input bound (8). In the oriented comparison with the true field use the closest $H$ element to the transported mean. Its differential on $\mathfrak h$ is the identity. On the small chart all these maps have two derivatives bounded by fixed powers of $b$, since the spectral projection and the positive-mean basis do and the sections are smooth. Subtract at the diagonal as in (5). The linear term in (5) is now projected on $\mathfrak h$ and its norm can only decrease.

* When revealing the input block, keep the corrected frame on the block, with its independent output rotation on its column index. Denote this observation by $R_j(Q)$, recording zero when the cutoff vanishes. Given the internal input links, a nonzero record determines the output rotation, since the columns are independent as vectors on the block. When the record is zero no incident centre uses the rotation. On the regular chart the same information is given by the nearest $H$ element to the rotated frame at the central vertex alone. Indeed the unrotated value in any chosen section can be computed from the internal links, and nearest projection commutes with the rotation. The logarithmic differential before rotation is the central value of the mean-zero solution $p$ in the proof of (5). For an input gradient this is the site gauge at the centre minus its block mean, in the convention $a_{xy}=\phi_x-\phi_y$. Substitute $p_x=\phi_x-\operatorname{avg}_Q\phi$ into the block equation. The whole record, also off the chart, is covariant.

At each coarsening apply the modified rule to the preceding array. Use independent Haar $H$ site frames. Except on the final grid $i$, use independent right noise on $H$ with Haar density proportional to $\exp(-K_j\|1-U\|^2/2)$ on the positive links, where
$$
             K_j=X_j b_j^{-1/10}.
$$
Use the transpose on the reverse link. On the final grid draw each matrix $Z$ in $H$ with density proportional to $\exp(-K_j\|Z-W\|^2/2)$ about its output centre $W$. This agrees with right noise for $W\in H$ and has full support also at a singular centre. Write $Z_j$ for the resulting link readings. The frames $R_j$ are separate observations, never inputs to the next averaging. Thus
$$
 X_0\ \longrightarrow\ Z_K\ \longrightarrow\ Z_{j_{n-1}}\ \longrightarrow\dots\longrightarrow\ Z_i                       \tag{AV4}
$$
is a Markov chain. Given $Z_{j'}$, where $j'$ is the next finer index after $j$, the $R_j$ are drawn independently over the blocks. Given also these records, the $Z_j$ are drawn independently over the positive links. This follows from the construction, including on a block of zero cutoff. The dependence of a single output and its seeds on the microscopic row is confined to distance $C a_j$, by summing the stencil radii.

<a id="lem-pinned-data"></a>**Lemma `lem-pinned-data`.** In a fixed bounded region $N$ one can draw $Z_i$ from the two parts of the microscopic row at distance at least $g_k$ from the sphere, with an error tending to zero in joint variation with the whole microscopic field. One can keep simultaneously the finer readings and their frames at any sites whose entire ancestry stays outside a fixed neighbourhood of the sphere. Only links in a fixed enlargement of $N$ are needed to simulate its part of $Z_i$.

<a id="lem-global-reached"></a>*Proof.* Apply `q-global` with the corrections in [Spatial frames](#av-frame). The needed uniformity in $K$ follows as in the [check at fixed gap](YM4_Sphere_Localisation.md#check-of-g). In particular the spatial moment recursion is started at $K$ with zero error. The [local sums](../Archive/04-Wilson-RG/YM4_RG_Local_Sums.md) on the way to $k$ use the index of the output in their strength and support estimates. For the jump across the gap use $1+\log k$ in the width, independently of $K$. The number of chains down from $k$ for outputs in a fixed box is at most $C_N\exp(Ck)$.

We specify how to include the noise and the additional observations. In the [bridge](../Archive/06-Spatial-reconstruction/YM4_Spatial_Bridge.md) all corrected frame comparisons are in $H$. Project the fitted rotation onto $H$ in these frames. The true rotation belongs to $H$, so the nearest-point inequality still applies. Couple the second Haar rotation to the first by the comparison rotation at each output. Equivalently conjugate a common right noise by the relative frame at its terminal site. Given the earlier fields the second rotations and noises have precisely their product laws, and the discrepancies are unchanged by common right noise. A single noise displacement has $p$-norm at most $C_p b_j^{1/20}/\sqrt{X_j}$ by integration in a fixed identity chart and the exponential tail. This fits the additive allowance in (9) of the global estimate. Choose identical seeds wherever the two computations agree with their input frames. In particular all extra observations in the assertion are identical in the coupling, for $i$ large enough that the propagated discrepancy of range $C a_i$ does not meet their stencils. One may take the fixed distance in the assertion larger than $2C a_i$.

The argument for (10) inside the central range of the global estimate requires a further precaution. In its fixed $J_*$ preceding jumps exclude noises of size greater than $b^{-H_1}$ in the prescribed enlarged subtree. The complement costs $O_q(j^{-q})$ for all $q$ by the preceding tail and a polynomial union bound. On success these perturbations cost $b^{-H_1+C(J_*)}$ in the recovery of the common chart, by (4) at each of the finitely many steps. Increase $H_1$ before choosing $\delta$. For a chain in (13), first keep a subfamily with disjoint $J_*$-step windows. Among its failures either at least half have an excluded noise or at least half have one of the original witnesses away from the common point. The former use disjoint sets of independent seeds. For the latter the witness calculation uses exactly the same clipped local readings, now with the extra local independent noises. Their deterministic supports and the bounded-thickness count are unchanged. Sum over the choices of the subfamily. This keeps the arbitrary power per selected failure without ever conditioning the original witnesses on success of a noise constraint.

For the final noise compare $\exp(-K_{i}\|Z-W\|^2/2)$ and its normaliser at the two centres. Their logarithms change by at most $C K_{i}D_e$. At fixed $i$ this proves the smoothing step for every centre. Since only finitely many links are requested at fixed $i$, (1) of the global estimate and disintegration before this last noise give joint variation tending to zero. The simulation itself uses independent seeds. The coupling uses the hidden microscopic field only to compare the laws. $\square$

<a id="est-av"></a>**Estimate `est-av`.** Write $t$ for the mesh index of the inner radius $r$ of a cubical annulus, so $a_t\asymp r$, and put $b=t^\delta$. Allow outer to inner ratios comparable to $b$, with fixed bounds on the comparison constants. Let $j<K$ be a spatial index of (AV4), and $j'$ the next finer index. Use the following observations.

1. Hold the $Z_j$ links throughout the annulus.
2. For any deterministic subset of the $j$-blocks hold all internal $Z_{j'}$ links of the block and the mark $R_j$ there. One may also hold any crossing links between these blocks. If $j'=K$, use quotient links and any full plaquette products with all their boundary links present. Include each newly available plaquette at the latest when completing the row.

Use shells of the original links and independent spatial seeds of width $C a_j$ at both cuts, with $C$ large enough for all stencils. Group the block readings in 2 together. Assign readings at a cut to one interval only. End portions can be moved as in [`lem-thick`](#lem-thick). For
$$
           r/a_j\ge b^{P-d-2},                                                     \tag{AV9}
$$
the two tails in [`est-R`](#est-R) are at most $t^{-q}$ for every fixed $q$, with tolerance $b^{-\kappa}$, where $3/2<\kappa<2$. The constants are uniform in $K$ and the deterministic subset. The powers $P,d$ are chosen below. The assertion concerns the unselected periodic law. The estimates are local and use the compatible periods of `q-paths`.

We give the induction, including the cost of all the finer arrays. The input at $r/a_j\le b^P$ is the [small annulus comparison](#av-terminal) below. The other input is [`lem-filled-transfer`](#lem-filled-transfer) for a complete microscopic row with no opening. Use a slightly larger exponent than $\kappa$ for both inputs. The latter proof applies with zero initial thickness, by taking the faces one quarter of a lattice step outside the row. We use [the two clippings in (MF4)](#lem-middle-fill) and the notation $\mathcal E$ of [(AR)](#lem-averaged-rings).

*Completing the row.* Take $r/a_j>b^P$. Within this annulus adjoin first the missing observations in 2, then those of the next finer pair, continuing down to $K$. At the last step include the complete microscopic centre record of [`lem-centre-record`](#lem-centre-record). Call the added list $R$. Always retain the original observations $T$. Use nested spatial annuli at time zero. All additions are between radii $2r$ and $br/2$, and each completed array covers the annulus between $4r$ and $br/4$. At step $m$ with $j\le m<K$ write $v=m-j$ in ordinary mesh indices. Leave at least $c r/(1+v)^2$ between either end of the new support and the preceding end, allowing also for the incident blocks. This is possible by summability and $a_m=a_j L^{-v}$. For example move both ends inwards by $c' r/(1+v)^2$ at each step and complete all blocks meeting the smaller annulus with two layers of neighbours. Assign link crossings when both incident blocks are complete, and assign full plaquette products when their links are complete.

Write $I,E$ for the two endpoint shells. We claim that
$$
             {\cal E}_{b^{-\kappa}/64}(I,E\mid T,R)=O_D(t^{-D})                       \tag{AV10}
$$
for every $D$. Choose two further cuts strictly inside the completed part with fixed factors of room. First retain the complete microscopic row of this smaller annulus. It has the product topology used in `lem-face-history`. Its centre record can be lifted for this comparison. The rotation at each vertex by a central element fixes **all** the observational data and the original endpoints, which have disjoint supports from this middle. The lift law therefore remains the product site randomisation also given those data.

Enlarge the two raw endpoints up to the new cuts. Given the raw middle row, the complete spatial records there can be drawn independently of the enlarged endpoints on a slightly smaller annulus, by the forward spatial computation. Here are details needed to condition on the rest of the records. For each level in turn, starting at the microscopic row, reserve a middle list whose predecessors are all reserved, shrinking at each end by at most $C a_m$ for a step onto grid $m$. Reserve the block marks first and then the links between them. The total shrinking is $O(a_j)$. All reserved data occur in $(T,R)$ and their joint kernel depends only on the raw middle. The remaining site and link draws at each level use only the previous reserved data and variables of their own end. Indeed given the block inputs and the recorded frame, a site rotation is either determined or has no effect. The noise of a link is never used again except through the value drawn. Thus the remaining data are two separate kernels on the enlarged endpoints with the reserved data held. This argument also works with zero centres. No disintegration of an unobserved spatial history across a cut is used. Apply the complete row comparison to the enlarged endpoints, then the kernels and the end conditioning of `lem-thick`. Averaging the middle lift does not change the desired laws. This proves (AV10).

*Which observations occur when charging an addition.* Group the new blocks of step $m$ in spatial cubes of side
$$
        u_v=r b^{-d}L^{-\nu v},\qquad 0<\nu<1,\qquad n=t+\lfloor\nu v\rfloor,\qquad B=n^\delta .
$$
The letter $B$ in this counting argument denotes a ratio, distinct from the fixed number of steps in `lem-start-av`. There are at most $C b^{3(d+1)}L^{3\nu v}$ groups at this step. Their diameters are $O(u_v)$, since $u_v/a_m>b^{P-d} L^{(1-\nu)v}$. Include the crossing links and the last plaquettes according to the preceding rule. For a group $A$, let $T_A$ be $T$ and **all** preceding additions. In a ball of radius $c r/(1+v)^2$ about the group, $Z_m$ is complete with room. The partially completed finer layer is of type 2 above. There are no still finer readings there.

For clarity about earlier levels, retain the known $Z_m$ on the whole ball, including the centre. Any older observations can be generated from these values, the $Z_m$ outside the ball and independent coarser seeds. This follows successively from (AV4), including the marks, since none is an input at a finer level. Thus one can give the exterior the remaining $Z_m$ and the needed exterior data and impose the older observations at the outer end given the known data. For the original outer shell include its spatial seeds as well. These are disjoint from the ball and have no role in the draws there. Equivalently condition first on all observations up to the present pair of resolutions in the ball, attach the older ones to the exterior by a kernel depending also on those observations, and apply the end conditioning inequality. This costs a fixed factor in the tolerance and the excess, **once**, independent of the number of coarser resolutions. The same reasoning applies to the end observations of the parent. In particular an old coarse stencil spanning several child annuli does not give an extra observation in any of them.

*Size of the lists.* Choose $\kappa_-<\kappa$ above $3/2$, then small $\alpha,\eta>0$ with $2\kappa_-(1-\alpha-\eta)>3$. Keep consecutive annuli of ratio $B$ beginning at $B u_v$, with outer radii at most
$$
                 \frac{c}{B(1+v)^2}\min(r,a_{\lfloor\alpha n\rfloor}).
$$
Their number $N_v$ satisfies
$$
       N_v\ge d-5+(1-\alpha-\eta)\nu v/\log_L B .                              \tag{AV11}
$$
Indeed divide the upper endpoint by $B u_v$ and use $r\asymp a_t$, $b^d=B^d(t/n)^{d\delta}$. For each fixed $\eta$ the factors $(1+v)^2(n/t)^{d\delta}$ are bounded by $C_\eta L^{\eta\nu v}$. One spare power pays the constants and one pays the rounding. The indices range from at least $\alpha n-O(1)$ to $n+O_d(\log n)$ and are strictly larger than $t$. The prescribed ratios stay within fixed factors of the powers of these indices. Use a fixed window broad enough for this, taking the nominal ratio of each new list from its own $n$. In (AV9) for the children one has $B u_v/a_m>B b^{P-d}L^{(1-\nu)v}$, which suffices even at the upper end of the index range. This proves the claim on the geometries by induction towards smaller radii. Choose $d$ large first, then $P>d+10$ with room for the terminal estimates.

*Probabilities.* Suppose inductively that the two one-interval probabilities at finer radii are bounded by the corresponding inverse $q$th powers. The horizon is finite at each $K$. Uniformly in all the lists one has
$$
 {\cal E}_{\epsilon_v}(A,E\mid T_A)\le e_v,\qquad
                  \epsilon_v=C B^{-\kappa_-(N_v-256)}.                         \tag{AV12}
$$
Here for any fixed $q$ sufficiently large the bounds can be taken as follows, with $N_*$ fixed independently of $t,K$.
$$
 e_v\le
 \begin{cases}
    C_q n^{-4q},&N_v\le N_*,\\
    C_q n^{-c_* q N_v},&N_v>N_* .
 \end{cases}
$$
The constant $c_*>0$ may depend on the ratio power $\delta$ and $\kappa-\kappa_-$. Choose $N_*$ after these constants. For short lists apply (AR) with $256$ failures and a sufficiently large power in its separated comparison. For the bounded lists the necessary upper comparison by twice the product plus negligible mass also holds in the transition to the bare cutoff. Indeed reduce to two bare boundaries by the plaquette property. Use the local reverse draws of `lem-sampler-cut` for both boundaries, choosing the reached mesh comparable to the smaller radius divided by $B$, with a margin $B^{1/2}$ in reached units. The stencils are disjoint, the graphs polynomial, and the unconditioned comparison of `lem-bare-rings` uses the same `lem-reached-joint` on that mesh. If the desired grid is finer than the cutoff use the bare comparison. The separation power and the powers of the graph sizes in this argument are fixed independently of $N_*$. Only two neighbouring retained positions need to be separated in applying the product bound inductively.

For long lists we give the uniformity details. Increase $N_*$ so that $K\ge n+C_0'\log n$ when $N_v>N_*$. This is possible since $K-n\ge (1-\nu)v-O(1)$ and $N_v\le d+C+\nu v/\log_L B$. Take $C_0'$ large enough for `q-paths` on the whole window. Keep one position in every $C_\delta$ when multiplying the single-path failures, using the polynomial width required by (3) of the [Wilson shell calculation](../Archive/04-Wilson-RG/YM4_Wilson_Shell_Decay.md). The width there is fixed independently of the desired inverse power. The proof of [`lem-count`](#lem-count) then bounds a specified $h$-fold failure by $n^{-c_\delta qh}$ for $q$ sufficiently large. Indeed on the extracted sublist the one-path contributions use $(\alpha n/2)^{-q}$ or its square root, the separated comparison can be used with an arbitrarily higher inverse power, and the crossed case uses the kernel replacement with exponent $q/8$ before the choice of class. The additive error $\exp(-c n^{3/2})$ survives the at most $C n/\log n$ positions and all their choices. Independent seeds can be included by integration on the separated supports. Use a fixed small fraction of $N_v$ as the number of allowed failures in the last paragraph of (AR), choosing that fraction so that $(4B^{-\kappa})^{N_v-\lceil c' N_v\rceil}\le B^{-\kappa_-(N_v-256)}$. Summing the $2^{N_v}$ choices gives (AV12). The application to a bounded packet at the outer end instead gives the squared influence in `lem-chain`, with no loss from the end conditioning if the extra observations are included in its outer kernel.

*Singular data.* Use the ratio of the two densities relative to their sum, declaring either singular part bad. Here is the justification of the two-path calculation in this convention. On a path with all the specified transitions good, the density relative to the replaced path law in `lem-count` is the product of the ordinary ratios times the restrictions to these good sets. Call it $L$. In the two-copy argument the denominator is at least $\mathbb E_Q[L\mid\mathcal D]$ on the absolutely continuous part of the data law. The numerator is bounded by the square of this conditional mean and by $4^h Q_{\rm pair}(H\mid\mathcal D)$ for the specified crossing event $H$. Where the original data marginal is singular there is no contribution with these good transitions. Thus the same geometric mean bound applies.

For the product of signs, order the two states at each cut measurably and keep all unordered pairs. At a good position the conditional odds of swapping the two suffixes are the cross ratio even given all the other relative signs. To see this, replace just that transition by $Q_i$ in the two paths. Under the replaced law the swap preserves the law given the data, and on the event of four good ratios both orientations have the two density factors above with the same normalisation. The odds depend only on the unordered states in this interval and the choice of relative sign, since a simultaneous reversal exchanges the two factors. Thus given the bad signs the good relative signs have product law. A tie may use independent labels. The product bound uses one at every bad position and remains valid, without an absolute continuity claim about the whole conditional law.

*Summation.* By (AV11),
$$
  \sum_v C b^{3(d+1)}L^{3\nu v}\epsilon_v^2
      \le C' b^{3(d+1)-2\kappa_-(d-5-256)}
           \sum_{v\ge0}L^{-[2\kappa_-(1-\alpha-\eta)-3]\nu v}.
$$
Take $d$ so large that the first factor is $o(b^{-2\kappa}/(\log t)^2)$. The sum of the errors with the same counts is $O(t^{-2q})$ for $q$ large. In fact $N_v\le N_*$ implies $v\le C_{N_*}\log t$, so the short lists cost a fixed polynomial times $t^{-4q}$. In the long lists keep half the power for $t^{-3q}$ by increasing $N_*$ and use the other half for $L^{-5\nu v}$ by (AV11) and a sufficiently large $q$. No factor depending on $K$ is left. Consequently (AS) gives $\mathcal E_{b^{-\kappa}/8}(R,E\mid T)=O(t^{-2q})$. Combine with (AV10) as in (MF4), then pass from excess to the two tails using the spare fraction of the tolerance. The resulting bound $C t^{-2q} b^\kappa\le t^{-q}$ closes the induction. The proof works for arbitrarily large $q$ with the same choices of powers. $\square$

<a id="lem-averages"></a>**Passing from the estimates to (H1).** Two passages are needed because recovery uses a thin time interval, whereas (AV4) is entirely on the row. Let $\ell=k+\lceil C_5\log k\rceil$ with $C_5$ large. Take the microscopic box $D$ of [`lem-centre-record`](#lem-centre-record) with half-width $H_\ell\asymp \ell^{63}a_\ell$, increasing the power if necessary for `q-recovery`. Use its induced links. For the bounded packet $F$ of positive clearance let $f=P_{X_0}F$. Then
$$
        \|P_D F-f\|_2=o(1)
$$
in the ordered limits by the two bounds there. The same holds for the centre record by averaging at the vertices. The time coordinate does not wind.

*Removing the thickness on a fixed box.* Take a smooth spatial function $0\le\chi\le1$, zero on the prescribed box and one outside a fixed enlargement. In $D$ retain initially the full induced links through heights
$$
                  |x_0|\le H_\ell\chi(x).
$$
The loss in squared prediction is $o(1)$ as $\ell\to\infty$. This assertion holds on any fixed box, irrespective of the spatial volume used for recovery.

To prove it, increase the positive height from $H_\ell\chi$ to $H_\ell\chi+(1-\chi)s$ and reflect at time zero. Increase $s$ from zero by using successively $a_K,a_{K-1},\ldots$ up to $H_\ell$, shortening the last step. For a step of size at most $a_p$ sum a nonnegative smooth partition of unity of spatial mesh $u=a_p p^2$, in any order. Multiply each term by the change of height times $1-\chi$. At a prefix the upper height is the old smooth height plus $0\le\psi\le a_p$, with $\|\nabla\psi\|_\infty\le C p^{-2}$. Add all newly occupied vertices and incident links of the induced graph, pairing reflected changes with nearby supports and otherwise taking one immediately after the other as in `lem-face-history`. This gives at most $C a_p^{-3}$ groups of diameter $C u$. For any such group use concentric annuli from $p^{C_6}a_p$ to $a_p^\alpha$ as in `lem-tube`, with the power $C_6$ large for the initial bare window and `q-paths`. Omit at most four positions at the height of the group. Take $\alpha>0$ small.

Here is why the complete-layer comparison applies to the prefixes. The old smooth graph and its reflection have bounded curvature and bounded inverse reach uniformly in $p,\ell$ by the graph Taylor inequality. The small perturbation need not have bounded second derivatives uniformly in $p$. Perform (FH1) for the upper domain in the coordinates **before** $(x,t)\mapsto(x,t+\psi(x))$ and for the lower one before the reflected map. Take the images of these two domains and intersect. Each map and its inverse distort distances by at most $1+C p^{-2}$ and preserve vertical lines. Thus a margin $w/2$ still covers $w/3$, which suffices on choosing the sampling margins smaller. Every increment is in a ball of radius $C u_{\rm parent}$ and the face counts are unchanged up to fixed constants. Here $u_{\rm parent}$ is the covering side of the current interval in (FH1). Each mapped face on a ball of radius $S$ differs, after recentering, from the old chart by at most $C p^{-2} S$. In particular the affine approximation is preserved. In a coordinate of maximal normal component the original defining function has a directional derivative of absolute value at least $1/3$ on the local chart. Composition with the inverse map changes this derivative by at most $C p^{-2}$. This gives the same graph and column bounds used in `lem-filled-transfer`, also for the parallel enlargements made **before** taking the image. The upper and lower domains still contain the two respective half spaces at time zero, since $\psi\ge0$. In the thin case the two translated graphs have small slope by the contained half spaces, as in `lem-face-history`. Between the two members of a reflected pair only the support of that one pair is outstanding. At a thin child it is inside the inner cut. At a one-face child the opposite face stays outside. This proves the required geometry at every depth without adding the changes of the normals.

Hence `lem-count` and `lem-chain` bound the squared gain of one group by $C p^C a_p^{2\kappa'(1-\alpha)}$ for $\kappa'<\kappa$ with $\kappa'(1-\alpha)>3/2$. The sum is bounded by
$$
     \sum_{p\ge\ell-O(\log\ell)} C p^C a_p^{2\kappa'(1-\alpha)-3}=o(1).
$$
The initial and final complexes retract vertically onto the rectangular row. Indeed a horizontal cell at positive height occurs at all smaller nonnegative heights, and likewise below the plane. We can therefore replace their full links by their centre records in the two norms, by site invariance at positive clearance. This proves the assertion. Since the two data sets are nested, the difference of their two predictions tends to zero in second norm.

*Completing the spatial averages.* In the region where $\chi=0$ take a fixed neighbourhood $N$ of the sphere with a positive spare margin. Take successively larger neighbourhoods $N_j$, beginning with $N_i=N$, with enlargement $C a_j^\alpha$ at a step from $j$ to $j'$. They stay inside the spare margin if $i$ is large. Use unions of full spatial blocks, with the crossings assigned as in `est-av`. Initially retain $Z_i$ in $N_i$ and retain the finer layers outside the corresponding $N_j$, with the block frames when their input blocks are present. At the microscopic end retain the centre record outside $N_K$ with the tapered heights just described. More explicitly, one may use the whole rectangular row with a spare outer stencil margin for each coarsening, the margins decreasing towards the coarser grids. For each step declare the blocks meeting $N_{j'}$ unfinished, retaining their marks and internal input links only when they are completed. Retain initially the links between the other blocks. Rounding this way changes the boundaries by $O(a_j)$ only. All finer data retained initially are computed away from the sphere. The initial $Z_i$ and all these data are jointly available as in `lem-pinned-data`.

Now complete successively the blocks of each next finer layer, with the associated marks. Once the whole next layer is present, dropping the preceding layer and its marks does not change the prediction by (AV4), since no coarser seed is used by the remaining data. During a step every group has a margin of order $a_j^\alpha$ before still finer observations occur. Earlier coarser observations have been dropped. The intervening annuli thus have precisely the form of `est-av`. At the last step include all microscopic spatial plaquette products according to that rule. With a fixed large $P_1$, group blocks at spatial side $a_j b_j^{P_1}$, using at most $C a_j^{-3}$ groups, and begin the annuli at a slightly larger polynomial multiple of $a_j$, sufficient for (AV9) and `q-paths`. Denote by $\mathcal D_0$ the initial observations and by $\mathcal D_*$ the final tapered centre record. All projections here are taken on the original probability space with the private seeds. The difference of the two squared norms is the sum of the gains, so
$$
  0\le\|P_{\mathcal D_*}F\|^2-\|P_{\mathcal D_0}F\|^2
       \le \sum_{j\ge i} C j^C a_j^{2\kappa'(1-\alpha)-3}.                         \tag{AV5}
$$
Indeed each gain uses `lem-chain` with $F$ itself exterior to the last cut, and `lem-count` as above. At the end, conditional on $\mathcal D_*$ the initial observations are a kernel with independent seeds. Consequently the left hand side is $\|P_{\mathcal D_*}F-P_{\mathcal D_0}F\|^2$. This identity does not require nesting after the redundant levels have been dropped.

At fixed $i$ use `lem-pinned-data` on the bounded region of $Z_i$ near the sphere, retaining all exterior data. The joint variation error costs at most four times that error in the bounded squared loss against $f$. Average the simulated predictor over its independent seeds. First let $k$ and then $i$ tend to infinity. By (AV5) and the removal of thickness this gives predictors converging to $f$ from the microscopic links in $D$ outside the gap $g_k$, with a fixed factor allowed for the edges. This is the raw-link conclusion used in [`lem-germ`](#lem-germ) immediately before (8). Take $C_5$ large enough for $g_k\ge\ell^2(H_\ell+C\ell\rho_\ell)$ and apply (8) there at level $\ell$. This proves the stated implication to (H1) in the scope of that lemma. It does not require identifying an exact microscopic link with a limiting Wilson operator. $\square$

<a id="lem-start-av"></a>**Lemma `lem-start-av` (the likelihood at a restart).** In this lemma $i$ denotes the current coarse index $j$ of `est-av` and $b=i^\delta$. On a region of radius at most $b^A a_i$, including a bounded enlargement of its stencils, let $i'$ be the next finer index in (AV4). Given $C_2$, choose $B$ large after $A,\Gamma,C_2$, then $\delta$ small. The following replacement costs $O(b^{-2C_2})$ in conditional variation off a set of probability smaller than every power of $i^{-1}$. We use the stronger joint ratio estimate in its proof.

*Restart of the spatial computation.* Use the two computations on the **whole** row, one starting from $Z_K$ and one from $\pi V_{i''}$, where $i''$ is $B$ jumps finer than $i$ or the last index $K$ if that comes first. In the latter case no replacement is made. In the other case add the usual site rotations and noise at $i''$ and couple all subsequent rotations and noises in the comparison frames of [the global estimate](../Archive/06-Spatial-reconstruction/YM4_Spatial_Global.md). All estimates concern the unselected comparison cube. The discrepancy at the restart can occupy a three-dimensional array. In particular the surface count in (10) of that estimate does not apply.

Write $d_j(p)=\sup_e\|D_e\|_p$ for the aligned link discrepancy at one stage. The individual comparison with $\pi V_{i''}$ gives $d_{i''}(p)\le C_p b^{(\Gamma+2)/10}/\sqrt{X_i}$ up to constants for the fixed number of jumps. Work on a block pair of side $s$ in the input units of a jump. The derivative formula (5) of the global estimate bounds the next discrepancy before noise by the norm of $T_s^3 e$ plus $C s^{C_1}\eta\max D_f$, where $e_f$ is the skew part of the aligned product. This formula holds when both input arrays are orthogonal and in common frames of size $\eta\le s^{-C_1}$. In the true tree frames this restriction costs $O_q(i^{-q})$ in probability for each $q$, with $\eta=i^{-1/32}$ after decreasing $\delta$. Use the individual link bounds, the plaquette bound for the true field and a union bound. The restart comparison frames at $i''$ are the ones from the individual comparison of the first computation. At later stages take the overlap polar part (3) of the global estimate. The aligned second computation is close to the first by (4) there, allowing a fixed polynomial in the jump ratios over these $B$ steps. All powers are fixed before $\delta$ is chosen.

The input $e_f$ in the true frames is bounded, has $p$-norm at most $d_j(p)$ and is local in the finer history in a bounded enlargement in the current mesh. Its site action is conjugation by the adjoint representation on real skew matrices. There is no invariant vector, since the commutant of the adjoint representation is scalar for the Lie algebras in the construction. Thus [(1) of the local sum estimate](../Archive/04-Wilson-RG/YM4_RG_Local_Sums.md) applies with the same centring argument as in the verification on the large period in the global estimate. The coefficients have second norm at most $s^{-1/2}$ and first norm at most $Cs$. Hence
$$
  d_{\rm next}(p)\le C_p\big(s^{-17/40}+s^{C+1}i^{-1/8}(1+\log i)^C+
                           s^{C_1+3/p}i^{-1/32}\big)d_j(p)+O_q(i^{-q}).
$$
The last term inside the parentheses bounds the maximum over $O(s^3)$ edges. A common right noise in the aligned frames preserves the discrepancy. Since $cb\le s\le Cb^{\Gamma+2}$, with $\Gamma$ fixed in the schedule above, the coefficient is at most $b^{-1/4}$ for large $i$. This proof uses only a fixed number of jumps. For $B$ prescribed, the two arrays before the noise at $i'$ therefore differ by at most $b^{(\Gamma+2)/10+1-(B-1)/4}/\sqrt{X_i}$ on the required polynomial patch outside a set of probability smaller than every inverse power. Use high fixed moments before the union bound.

*The joint comparison.* Keep the common original history, the randomness used up to this last noise and the independent final site frames, aligned by the overlap rotations. Write this record as $\mathcal B$. Conditional on it the two readings at $i'$ have centres $U_e,U'_e$. Both are orthogonal on the retained set. Under either law the reading lies within $C\log i/\sqrt{K_{i'}}$ of its own centre on all retained links outside a negligible event, by the chord tail. The normalisers coincide. Expanding the difference of the two squared chord distances bounds the absolute log ratio per link by
$$
    C\sqrt{K_{i'}}\log i\,|U_e-U'_e|+C K_{i'}|U_e-U'_e|^2 .
$$
Include the entire predecessor neighbourhood for every local output used at $i$. The number of links at $i'$ is at most $Cb^{3(A+\Gamma+5)}$. Choose $B$ so that
$$
     |\mathsf r-1|\le C b^{3(A+\Gamma+5)+\Gamma+5-(B-1)/4}\le b^{-2C_2}.                \tag{AV6}
$$
The exceptional part is discarded under **both** laws, so that no ratio of the singular noise orbits on failure is used. Equivalently the two joint probabilities are bounded by $1+2b^{-2C_2}$ times one another plus positive measures of masses $O_q(i^{-q})$ for all $q$. The kernel from $Z_{i'}$ to $Z_i$ is common. The bounds pass to any further common kernel or marginal. Disintegrating over the common observations, discard data where either error measure has marginal density exceeding $b^{-2C_2}$ relative to the sum of the two data marginals. Markov's inequality costs only a polynomial factor. Elsewhere the two data densities are comparable to within $O(b^{-2C_2})$, and the conditional variation error is $O(b^{-2C_2})$. This argument retains the **values** of the last noisy links. It does not retain the random numbers used to produce their noise. In a separating record keep those values whenever a later stencil uses that link on both sides.

*Why the argument in a time strip does not follow.* Suppose for a moment that the bottom row and the upper face are fixed in their respective frames. The estimate formerly used was
$$
       X\|du\|^2+K\|\mathsf T u_{\rm tan}(0)\|^2
                    \ge c X h^{-2}\inf_\lambda\|u+d\lambda\|^2 .             \tag{AV7}
$$
Take a strip of $h$ mesh steps, and put $u_0(x,t)=h^{-1}\phi(x)$ on its vertical links, $u_{\rm tan}=0$. Choose a mean-zero bump $\phi$ in one Lie algebra direction, of spatial scale $D\gg h$. For transformations constant separately on the two faces the sum of $u_0+d_0\lambda$ on a vertical column differs from $\phi$ by a constant. Hence the infimum is at least $\|\phi\|_2^2/h$. The left side is $X\|d_x\phi\|_2^2/h\le CX\|\phi\|_2^2/(hD^2)$. Removing the common rotation leaves this variation. The upper comparison of the straight classical Hessian with the curl form gives the same obstruction at the identity. If arbitrary site changes on the observed row are allowed, putting $u_0=0$ moves this variation into the gradient of the row frame. One cannot both quotient out those changes and use the full squared norm of the changed average as a penalty from the observed gauge orbit. In either formulation (AV7) does not give the asserted uniform decay in the strip.

There is also a separate issue with raising a one-shell bound in mean variation to the power $c C_1\log b$ in (AV8). The exact chain calculation estimates a mean of a product of cross ratios. A uniform bound on the means alone does not multiply. In (AV12) we use the averaged excess estimate (AR) on annuli before conditioning on the earlier cells.

<a id="av-terminal"></a>**The annuli at the bottom of the induction.** Let $b^{P-d-2}\le r/a_j\le b^P$, with the notation of `est-av`. We prove its one-interval assertion. Write $*=j''$ for the index in `lem-start-av` and take $A=P+4$ and $C_2>10$ there. First increase $P$ so that $P-d-2>10(\Gamma+5)$. Choose the number of jumps in `lem-start-av` afterwards. The whole annulus, with the stencils used below, has diameter bounded by a fixed power of $b$ on grid $*$. The indices $t,j,j',*$ differ by $O(\log t)$ and their strengths are comparable. Take $\delta$ small after all graph powers. We use $O_D(t^{-D})$ for an error of arbitrarily high inverse order, including $D$ larger than all fixed polynomial losses in the proof.

*The joint law, including the two ends.* Work with the original shells of microscopic links and spatial seeds. Replace the computation of $Z_{j'}$ only on the part of the spatial row between radii $2r$ and $br/2$. Retain output values at this level, not the uniforms of their last link noises. At $*=K$ use the original computation without change. At $*<K$ use the short computation started with the noisy adjoint row of $V_*$, including its independent Haar frames. In (AV6) the comparison can be made relative to common variables as follows.

Use independent site and link draws for the short computation, also independent of the true Wilson history and the original computation through $Z_*$. For the shared jumps use their transports by the overlap changes of basis for the long computation. At each step these are changes of the Haar site variables and conjugations of the right noises determined before the corresponding draw. On failure take any measurable comparison, using the identity if necessary. This gives the original conditional product law for the long draws at that step. The comparison at grid $*$ uses its finer history, the two input arrays and the true frames there. Subsequent overlap comparisons use only the two spatial arrays and the preceding changes. Thus recovering the long draws at a site uses short variables, microscopic and intervening history and independent variables within $C a_j$ of that site. These comparisons do not require a gauge fixing in the rest of the volume.

At $j'$ align the site frames but leave out the last link draws in the replacement region. Include among the common variables all endpoint seeds, all predecessor variables, and any unreplaced draws. None of the omitted draws is an endpoint seed. No mark from $j'$ to a still finer layer is observed here. The conditional laws of the omitted links are the two products in (AV6), after which the kernel producing $(Z_j,R_j)$ is the same. The argument gives excess $O_D(t^{-D})$ at tolerance $O(b^{-2C_2})$ for the **joint** comparison. In particular we have not replaced the law of the endpoints conditional on a prescribed noisy array.

After replacement retain, as the middle observations, the $Z_j$ links of a connected spatial cubical annulus with cuts rounded to $j$-blocks at radii $8r,br/8$, with the indicated input blocks and marks there. Assign all crossings of the retained input blocks as prescribed by the original observation, putting end fragments on the corresponding end. An exceptional ratio window of bounded size can be avoided by taking $t$ large. The following description gives an enlargement for the two endpoints with their end fragments.

* Include $V_*$ in the inner ball up to $12r$ and in the outer part beyond $br/12$ through the outer shell, with fixed spare margins. Include all levels of the short computation over these parts of the row, including their input stencils and frame marks. For vertices where two successive spatial grids have the same mesh (the noisy start at $*$) the mark is the site change itself. Only the input graph $V_*$ is four-dimensional.
* The original endpoint shells, the unreplaced end observations and the portions abutting the change of computation are obtained by separate kernels from these two enlarged records, up to $O_D(t^{-D})$ in joint variation. For the microscopic history in the two ends use [`lem-sampler-cut`](#lem-sampler-cut) from $V_*$, with radius $o(r)$, retaining the intermediate levels. At $*=K$ this is the identity. The relevant margins may be chosen as a small positive power of $t$ in units of $a_*$, since $r/a_*$ exceeds such a power. The replacement of the history is made before conditioning, with the short seeds independent. A short mark and the internal input links recover its site rotation on the regular chart. A noisy link and its oriented centre there recover its right noise. These are just the independent variables required for the preceding coupling at the two ends. At $j=i$ the terminal link density on $H$ can also be sampled by right noise on this chart. If uniforms in addition to the draws are used, disintegrate each against its draw. All short stencils needed for the unreplaced part and its interface lie well inside the enlarged end, disjoint from the other end. Short observations adjacent to the middle are already included as values. The remaining private variables in the two kernels are disjoint. Failures of the short charts anywhere in this polynomial graph cost $O_D(t^{-D})$ by `lem-single`, tree paths and the noise tails. No such assertion on the microscopic history through an unbounded number of levels is needed.

In particular the middle data and both enlarged records now come from a single graph of size polynomial in $b$. This use of the local sampler concerns its joint law with its reached input. No assertion about the conditional law of its seeds given just the noisy averages is made.

*Centre and frames.* Replace the base graph by its adjoint links for the graph comparison. For a full $V_*$ record required by either end kernel, choose a tree in each connected end graph. Every fundamental holonomy is in a fixed identity neighbourhood which injects into $H$, except on an event of probability $O_D(t^{-D})$. Indeed fill the cycles in the ambient polynomial cube by coordinate paths. The number of plaquettes per filling is polynomial and their distances to one are at most a logarithmic power times $X_*^{-1/2}$ outside such an event. This is the same small graph bound as in [`lem-reached-joint`](#lem-reached-joint). Thus the quotient determines the based holonomies in $G$ on that event. Lift a tree and use independent central site changes in the two disjoint end graphs. Their conditional distribution follows by averaging the original reached marginal over these changes. The short data are unchanged. At $j'=K$ every observed full microscopic plaquette in the middle is likewise determined by its quotient on the retained event. These operations are separate kernels on the ends and a function of held links in the middle. In particular no transport in $G$ between two disconnected held patches has been reconstructed. The underlying law is always that of the given unitary realisation of the compact connected simple group.

Draw an edge from the central input vertex of a block to its output vertex. Give it the nearest $H$ element of the rotated frame at that vertex, as in [Spatial frames](#av-frame). At a held block its internal links are present, so this is equivalent to the mark. Use these vertical edges also at all the otherwise unobserved spatial levels, on the regular chart. The held graph $N$ is connected. It contains the whole coarse annulus, and every held finer block is attached to its own coarse vertex, even if no crossing into another finer block has been observed. The enlarged graphs meet $N$ and are disjoint off $N$. One may include a complete block and its vertical edge at either end to ensure the intersection. All changes of the cuts so far have cost only fixed factors of radius.

*Comparison in coordinates on the graph.* We spell out the change of tree since the observations on the two resolutions need not commute with a choice of basis. First use a tree on the base graph and **all** the vertical edges. These form a tree on the enlarged graph with the intervening short levels, taking an input closure at the ends. In these coordinates the base chords have the law of `lem-reached-joint` up to its excess. Conditional on the lower levels the vertical edges of a level are independent Haar, from the site rotations, and its horizontal links are independent with chord densities in the resulting frames. In the tree gauge the vertical edges are identity. Equivariance removes their Haar values from the conditional law of the new chords. This holds on the regular chart, and the exceptional set can be discarded under both laws by the polynomial path bound and the chord tails. Thus the tree coordinates are independent Haar together with the chord law described here. This conclusion also follows by averaging over root-preserving site changes on the whole graph.

Use scaled logarithms, with common multiplier $\sqrt{X_*}$. In a frame of positive mean at each coarsening the linear law on horizontal and vertical edges is as follows, before passing to cycles.
* The four-dimensional potential $A$ has the current covariance of `lem-reached-joint`. Its tangential restriction is the first horizontal input.
* The next array is the translated straight-segment mean of that input plus independent centred Lie algebra variables on its positive links, of precision $K_\tau/X_*$ in the chord metric, where $\tau$ denotes its spacing. Take the identity mean for a duplicate initial grid. The vertical cochain is the central value of the mean-zero Neumann solution in [Spatial frames](#av-frame), zero for a duplicate. Use the mean and the Neumann solution on **the same** input.

Indeed take the linear part of the real chord coordinates in the vertical tree gauge. Changing from the positive-mean frame subtracts exactly the gradients of these vertical cochains, so the linear periods are as stated. The chord metric of the adjoint image is a fixed positive multiple of the invariant metric by simplicity. It is included in the precision throughout.

Here and below a comparison at any fixed extra power $b^{-J}$ is obtained by decreasing $\delta$ after the graph powers and $J$ have been chosen. To verify it, keep the scaled logarithms of **all** chords in this tree. On sets of probability $1-O_D(t^{-D})$ under either law they and the logarithms of all the paths used in changing trees are bounded by a fixed polynomial in $b$ times $(1+\log t)^C$. For the base this follows from the graph comparison, for the other levels successively from the chord tails and the derivative bounds in [Spatial frames](#av-frame). There are only a fixed number of jumps here. In the log density of each link replace the centre by its first variation and the chord difference by the difference of the Lie algebra variables. Taylor's formula, including the chart volume, bounds the total error by
$$
              C b^{C'}(1+\log t)^{C'} X_*^{-1/2}.
$$
For the normalisation translate the centre to identity and use the same Taylor estimate inside the logarithmic noise ball, bounding the two tails by their integrals. This includes the density used on the final grid since all its centres here are in $H$. The error is at most $b^{-J-2}$ by the strength bound and choice of $\delta$. The Gaussian density used in this step is nonsingular on the complete chord list. Its precision and covariance have polynomial norms. For the base this is the chord bound of `lem-reached-joint`, and for the other levels it follows by triangular substitution of the independent noises. The number of levels is bounded and all linear maps and inverse noise variances are polynomially bounded.

Finally change to a tree on $N$, extended first over the two end graphs separately and then over the remaining vertices. On chord coordinates the differential is the integer change of cycle basis, with inverse given by the opposite tree change. Each has polynomial norm. The nonlinear change consists of path products and inversion. In scaled coordinates its difference from this differential in value and first derivative is bounded by the preceding Taylor bound, with a larger fixed power. The inverse has the same property by the opposite products. Hence the logarithmic Jacobian relative to the linear map and the change of the Gaussian log density are $O(b^{-J})$ on the two retained sets. One can use a common root and restore Haar tree variables after the change. This proves the joint excess comparison on the adapted tree. Marginalise to $N$ and the two enlarged ends. The coordinates of each of these graphs now depend only on its own and the held tree variables and chords. This argument needs no inverse covariance bound on a selected subset of nonlinear observables.

It remains to bound the canonical correlations between the projected cycle spaces of the two ends in this linear law. We give the details, in particular at a block where one of the two observed levels is the microscopic field itself.

*Cutting off a vector orthogonal to the held cycles.* Work in units of a radius $S$ well inside the annulus. Use the sign of the cochains for which $d_\rho\phi$ is head minus tail divided by the spacing $\rho$. Equivalently change the sign of all logarithms above. Denote the rescaled base mesh by $\lambda$, the two observed spacings by $h=a_j/S$ and $s=a_{j'}/S$. In the transition region
$$
           h\le C b^{-(P-d-2)},\qquad  h/s\le C b^{\Gamma+2}.
$$
Use physical potentials (angle divided by mesh) and counting norms with cell volume on each grid. A unit vector for the covariance is represented by the transverse potential $A$ and the independent noise cochains $e_\rho$, with energy
$$
    \langle A,Q_\lambda A\rangle+
       \sum_{\rho}\frac{K_\rho}{X_*\,\rho}\|e_\rho\|_{2,\rho}^2 .                    \tag{AV13}
$$
Here the second norms in the sum are spatial in the chord metric. The factor $\rho^{-1}$ comes from squaring the angle $\rho e_\rho$ on a three-dimensional grid. We use the energy completion modulo base gradients, identifying a current with its Riesz representative. On the base $\|\nabla_\lambda A\|_2+\|A\|_4\le C$ and its trace on the row has bounded local second norm. Each noise has second norm at most $C b\sqrt\rho$. In these units the straight-segment operator $T$ is a positive normalised mean of parallel components. Its second norm is at most one, by Jensen and translation counting, and it maps a gradient to the gradient of the block mean. Its support at a step onto mesh $\rho$ has diameter $C\rho$. The same support and contraction bounds apply to a string ending at that mesh. Thus the propagated horizontal cochains $W_\rho$ have bounded local second norms. For any sequence going to the fine limit their traces at $h$ converge strongly on smaller regions to the tangential trace of a weak limit of $A$. Indeed the total noise contribution is $O(b\sqrt h)$ and the means converge on smooth fields, so use strong trace convergence as in `lem-flat-transfer` and contraction.

For a vector orthogonal to the held cycles, all periods on $N$ vanish. On the complete coarse part write $W_h=d_h\phi_h$. On each observed finer block and its held crossings write $W_s=d_s\phi_s$. The vertical relation is exactly
$$
                          \operatorname{avg}_Q\phi_s=\phi_h(Q).                    \tag{AV14}
$$
Indeed on a block gradient the Neumann solution at the centre is its primitive there minus the mean, in the convention of the vertical edge above. This is why one holds a mark only with the full internal block. Take out one common constant on a slightly enlarged equatorial annulus. The coarse primitive has bounded first-order second norm by Poincaré there. Write $J\phi_h$ for its trilinear interpolation. On the finer held blocks one has
$$
  \|\phi_s-\phi_h(Q)\|_{2,s}+
  \|\phi_s-J\phi_h\|_{2,s}\le C h.                                                \tag{AV15}
$$
The first bound uses (AV14) and Poincaré within each disjoint block. The second uses the differences to neighbouring coarse vertices. All norms of interpolants on a finer mesh in this calculation are bounded by the corresponding coarse norms with a fixed constant, by summing over each coarse cell.

Choose a smooth cutoff $\chi$ equal to one on the inner part and zero on the outer part, changing only in the transition. Begin with
$$
               A^\chi=\chi A+\Phi({\rm head})d_\lambda\chi,\qquad
               e_\rho^\chi=\chi e_\rho.                                          \tag{AV16}
$$
On edges use $\chi$ at the tail. We take $\Phi$ on the row equal to $J\phi_h$, with one change if the finer observation is hard, i.e. $s=\lambda$ with no noise. In that case put $\Phi=\phi_s$ on each held block. Thus $A^\chi=d_s(\chi\phi_s)$ on all held fine edges in that case. We give the extension of $\Phi$ off the row below.

We can make (AV16) exact on $N$ by changing the noises at the observed soft levels at a cost $O(b^{-2})$ in the **norm** from (AV13), uniformly over the blocks. At level $s$, if soft, prescribe $d_s(\chi\phi_s)$ on every held edge. At level $h$ prescribe the gradient of
$$
  \phi_h^\chi(Q)=
   \begin{cases}
     \operatorname{avg}_Q(\chi\phi_s),& Q\text{ held at the finer level},\\
     \chi(Q)\phi_h(Q),&\text{otherwise}.
   \end{cases}
$$
The correction to $\chi\phi_h$ has second norm $O(h^2)$ by (AV15) and cancellation of the linear term of $\chi$ on a centred block. Its gradient thus costs $O(h)$. Relation (AV14) for these new primitives gives exactness also on every held vertical edge.

To bound the changes, commute each multiplication by $\chi$ through the string of means. Their kernels are positive, have normalised column bounds in volume measure and are supported within $C h$ of the output. Thus the commutator error in second norm is at most $C h$ times the input second norm on the enlarged region, by Jensen. For the term $\Phi\,d_\lambda\chi$, replace $d_\lambda\chi$ by its output value at cost $O(h)$, and the input $\Phi$ by the primitive at the output head with the same cost in second norm. For this last estimate first use the $O(h)$ bound on the difference from $J\phi_h$ on the whole row by (AV15). The oscillation of $J\phi_h$ on each $C h$-ball is bounded by $C h$ times the largest coarse difference quotient there. Sum these bounds over coarse cubes, each used a bounded number of times, and apply (AV15) again at the finer outputs. This also works for crossing edges. There are only boundedly many levels. Hence at $s$ add the required discrepancy to the noise there and propagate it to $h$ by contraction. At $h$ do the same. Each discrepancy has spatial second norm at most $C h$, so their total energy norm is bounded by
$$
                   C h/\sqrt s\le C\sqrt h\,b^{(\Gamma+2)/2}.
$$
This proves the assertion by the choice of $P$. Use zero corrections wherever the cutoff is constant throughout the stencils. The resulting vector $B(\chi)$ has the original periods on the inner enlargement by $N$, and zero periods on the outer enlargement. In fact the primitive on $N$ equals the original one at the inner attachments and zero at the outer attachments. All input stencils of the end graphs stay inside the respective constant regions.

*Extension for the hard finer level.* The correction $g$ to $J\phi_h$ on the row is supported on the held blocks, with second norm $O(h)$ and the sum of the squared internal gradient norms bounded. Multiply by a fixed smooth collar cutoff equal to one on the transition. There is a bulk extension of $g$ of squared first-order second norm
$$
                    O\big(h(1+\log(h/s))\big).                                    \tag{AV17}
$$
For a spatial translation of length $z$ between $s$ and $h$ the squared second norm of its increment is at most $C z h$. On blocks where the translation stays inside, use the gradient and the bound $C z^2$. On the boundary layers use on each block the one-dimensional column estimate
$$
       \|g\|^2_{2,\text{layer of width }z}
            \le C(z/h)\|g\|_2^2+Cz h\|\nabla_s g\|_2^2 .
$$
This follows by comparing with every point of the column and summing, and works independently on both sides of a jump. For larger translations use $C h^2$. To see (AV17) directly, on a plane at height $ms$, $m\ge1$, use a smooth discrete spatial average at radius $ms$, doubled by reflection below the plane and cut off at unit height. Normalise the weights at each radius by their sum, taking a smooth nonnegative bump positive near zero. Their spatial difference quotients and their differences to the next plane divided by $s$ have zero sum, first norm at most $C/(ms)$ and pointwise magnitude at most $C m^{-3}/(ms)$. Subtract the value at the base point and use the translation bounds. The squared norms cost at most $C h/z$ for planes at $z\le h$, and $C h^2/z^2$ thereafter. The trace plane and first normal step cost $O(h)$ after multiplication by $s$, by the same increment bound. Summation proves (AV17), including the second norm by contraction. Thus the correction has norm $O(b^{-2})$ after increasing $P$. This is the only extension across boundaries of an arbitrary set of blocks.

For the qualitative limit extend $J\phi_h$ constantly in time near the row. Its tangential gradients converge strongly in second norm by the strong convergence of $W_h$: trilinear differences are transverse means of the forward differences, with bounded second norm and consistency on smooth fields. Fix the constants on the connected equatorial annulus. As in `lem-flat-transfer`, add smooth approximations vanishing near the row to obtain strong first-order convergence on the transition to the primitive continued by normal integration of $A$. The hard correction tends to zero by (AV17). For the quantitative bound impose the vanishing cube averages of `lem-hs` at subdivision $n\le\lambda^{-1}$. The trace inequality gives $\|A|_{t=0}\|_{2,\mathrm{loc}}\le C n^{-1/2}$, so $\|W_h\|_{2,\mathrm{loc}}\le C(n^{-1/2}+b\sqrt h)$. Use the constant-in-time extension with a collar cutoff and (AV17). Its first-order norm is at most $C(n^{-1/2}+b^{-2})$.

*From the cutoff to the joint bound.* Take the spaces and projections of `lem-reached-joint` for this enlarged graph in (AV13). The continuum limit of an outer unit vector at a fixed large ratio $L_0$ has exact tangential trace outside the shrinking inner hole by the strong convergence above. In the bulk this vector satisfies the same homogeneous equation off the row as in `lem-flat-transfer`. Indeed the adjoints of all spatial stencils are supported on the row. For the identity
$$
        \|B(\chi)\|^2-\langle (A,e),B(\chi^2)\rangle
$$
the second term is zero for the outer vector and the diagonal noise terms cancel exactly before the corrections. Terms containing a correction tend to zero by (AV13)–(AV16). The remaining expression is precisely the cutoff-square identity in `lem-flat-transfer`. The same reflection of the two-form and normal integration bound it in the limit by $C L_0^{-4}$. Pairing $B(\chi)$ with any inner unit vector therefore proves a directional bound $C L_0^{-2}+o(1)$, uniformly along the sequences of that proof. There is no assumed convergence of the energy at the inner hole.

For a fixed intervening annulus impose the $O(n^4)$ cube conditions above on each of two unit vectors. In the difference of the two pairings in `lem-hs` the two terms with $\chi e$ cancel by symmetry. The corrections cost $O(b^{-2})$ and the base commutator and primitive terms cost $O(n^{-1/2}+b^{-2})$. It follows that
$$
                   s_m(P_{\rm in}P_{\rm out})\le C(m^{-1/8}+b^{-2}).              \tag{AV18}
$$
For $m$ beyond the number of independent potential values in the transition one can impose their pointwise vanishing there, or just take $n$ of order $\lambda^{-1}$. The latter costs at most $C b^{-2}$ in addition since $\lambda\le h$. Here $m$ indexes singular values, independently of the earlier spatial indices.

For completeness, the insertion of full intervening bands used in `lem-hs` still has an exponentially small remainder. Include in each band the base links and the links and marks at **all** short resolutions on a slightly smaller part. The two residual vectors after subtracting the band projections have zero periods on the held graph enlarged by this band. On its middle subtract a base gradient equal to the primitive there. This lifts to the spatial grids by the successive block means and changes no periods, including those of the vertical edges. Every noise cochain vanishes in the middle too. In fact for a full input block its primitive fixes the output primitive by (AV14), and the mean of the input gradient is just the gradient of that primitive. Subtracting gives zero noise on every output link with both blocks present. This includes a duplicate input level. The margins exceed the sum of the stencil radii. Primitives on a band grow at most polynomially by path summation and can be extended by zero outside its vertices before taking the gradient. With a scalar cutoff changing strictly inside the band, the residual commutator in the base involves only exponentially long interactions and the noise commutator is zero. This is the projection insertion estimate in `lem-hs` with an error polynomial times $\exp(-c/\lambda)$.

All ranks are at most $b^M$ for a fixed $M$, which may depend on the number of jumps at the restart. Use $p>\max(4,M/4)$ fixed intervening factors in a final fixed-ratio annulus. By the singular-value product inequality in `lem-hs` their squared Hilbert-Schmidt norm is at most
$$
        C_p\Big(\sum_{m\ge1}m^{-p/4}+b^M b^{-4p}\Big)+o(1).
$$
Over the preceding annuli iterate the directional bound at a sufficiently large fixed ratio $L_0$ as in `lem-flat-transfer`. This gives $O(b^{-\kappa_1})$ in Hilbert-Schmidt norm for any fixed $\kappa<\kappa_1<2$. All constants used for these subdivisions are fixed before taking the scale index to infinity.

Now use the conditional normal calculation in `lem-reached-joint`. First transfer the joint graph law in the adapted tree, then the separate end kernels, the end conditioning, and the joint comparison (AV6). Each transfer uses the integrated clipping argument there or in `lem-thick`. In particular the normal means are conditioned on the common held data before they are compared. All these operations cost only fixed factors of tolerance and negligible mass. Taking an intermediate exponent strictly between $\kappa$ and $\kappa_1$ pays the factors and the last conversion of excess to two tails. This proves the terminal assertion of `est-av`. $\square$

### <a id="av-selected"></a> The argument at a prescribed ergodic state

Here we select the state **before** the resolution of the prediction goes to infinity. The almost-everywhere disintegration in `lem-ergodic` is not needed in this argument.

*Selected cell inequality.* Fix $\xi\in\Xi$. Use a single positive preparation for all the coordinate reflections, as in [the axial construction](../Archive/07-Grids-and-energy/YM4_Euclidean_Planes.md#selection-and-the-probability-space). It suffices here to use just the sixteen sign changes. With $G_m$ real, normalise $|D_{G_m}|^{32}d\rho$ to approximate the point mass, as in [IV, Section 10.5](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1633). In the positive orthant use $\delta+(\frac1N\sum_{j=1}^N\tau_{2blj(1,1,1,1)} G_m^{(r)})^2$ with the bounded replacements of IV, Lemma 10.1. Average that factor over displacements in a fixed box of side $W$ and carry the entire factor into the sixteen orthants by reflections. Use the product in the probability and its positive half in the reflection amplitude. Take the limits in $K,T,l,N,W,r,\delta^{-1},m$ in that order. At fixed replacement and selector bounds the terms with any repeated $j$ among the at most 32 factors cost $O(1/N)$. All other terms have intervals separated in any chosen coordinate, so trace Hölder in that coordinate permits separate transverse translations in the comparison with the divided insertions. Vacuum projection gives the weight $(\delta+|D_{G_m}|^2)^{16}$ by invariance of the vacuum functions and the spectrum condition. The product factors over the four quadrants of each pair of cuts. Thus [IV, (9.9)–(9.13)](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1638) applies with these same representatives. Bounded displacements change the averaged factors by $O_g(|x|/W)$ in supremum at fixed selector bounds, including for the half preparations. This gives translation invariance for varying bounded tables and permits moving a reflecting plane with its preparation. Use the [one-face argument](../Archive/10-Time-faces/YM4_Remote_Face.md#two-independent-histories-from-a-single-time-face) at fixed positive bounds before their removal.

Denote the selected probability at finite parameters by $\nu$. For a real bounded function $H$ supported strictly in a cell of side $B=uL^n$, the [selected estimate (2)](YM4_Sharp_Row.md#control-of-close-pairs) and [the pressure cost of shortening](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L742) give
$$
   |\nu(H)|\le c_B\left(\mathbb E_{\mu_{2B}}\prod_{q=1}^{16} H_q\right)^{1/16},
   \qquad \limsup_{\rm ord}\log c_B\le C(1+B^3).                         \tag{AV19}
$$
Here $H_q$ are the reflected copies, $c_B\ge1$ is common to all $H$, and the upper limit is taken at each fixed $B$. Indeed the two long time factors divided by the half normalisers have upper limit at most one by the interpolation in the selector proof. The pressure difference costs $B^4 O(1/B)$ in the logarithm. For fixed-size cells at arbitrary positions in a given bounded window one may use the same bound with a constant independent of the size of the window in the ordered upper limit. Translate the selectors, or use the same interpolation with the two empty lengths changed by fixed amounts before the separation limit. For an event specified also with private independent seeds apply the bound to its probability given the microscopic links. The other fifteen factors then have bound one. For a difference of kernels with an exterior argument, use instead the last two paragraphs of `p-exterior`. The other reflected copies are exterior to the designated target. Integrate first outside a fixed wall, keeping the selectors there, so the weight inside is the ordinary Wilson conditional integral.

*The annuli.* For the final chains in (AV5) and in the removal of the thickness, put the entire chain inside one fixed cell. Use the ratios and the exceptional sets computed in the unselected cube of side twice the cell side. Orient the chain **inwards**. Given the incoming raw outer shell, the law of the interval data and the inner shell is unchanged by the distant selectors, by the plaquette factorisation. This includes all the incident independent seeds. Hence the $P_i$ in `lem-count` are unchanged and we may take the $Q_i$ of that cube. In particular the four-factor cross ratios use exactly the same $w_i$. For the single-path events, including $u_i$ large at given incoming state, apply (AV19) to the **intersection** in the cube, where `q-paths` is used. This divides the arbitrary probability exponent by sixteen, only once. In the crossing argument replace the inward transitions while keeping the selected outer law. The denominator estimate and each bound using $u_i$ are unchanged. Thus `lem-chain` gives the same estimates with a larger initial inverse power. The constants before the ordered limits are bounded by a fixed power of the one cell factor, independent of the number of annuli and of the microscopic cutoff. The same application to the single event of disagreement of the two spatial computations proves `lem-pinned-data` for the selected law. All the cells used here have bounded physical size independent of $k$. No assertion about a bound on the density of the concentrating selectors is made.

*An entropy comparison for the selected marginal.* At a fixed cutoff let $m$ be the marginal of $\nu$ on the links strictly inside the cell of (AV19). There is a probability $Q^0$ on the microscopic torus of side $2B$ with that marginal in every reflected cell, in its respective coordinates, such that
$$
                      \mathcal H(Q^0\mid\mu_{2B})\le16\log c_B .               \tag{AV20}
$$
Indeed minimise the entropy at prescribed **average** of the sixteen transported marginals. As a function of that average the minimum is convex and lower semicontinuous by weak compactness on the finite product of compact groups and lower semicontinuity of entropy. Its conjugate at $16h$, for $h$ continuous, is $\log\mathbb E_{\mu_{2B}}\exp(\sum_q h_q)$ by the entropy variational identity. Jensen and (AV19) applied to $\exp h$ give the claimed bound by convex duality. Average a minimiser over the four coordinate reflections in the dividing faces. They act transitively on the sixteen cells, with the specified transports, and preserve $\mu_{2B}$. This gives the individual marginals without increasing the entropy.

Take now $i$ large, $D=2B/a_i\asymp L^{(4+1/10)i}$ with compatible rounding. All cutoff and selection limits precede $i\to\infty$. Apply the true forward transition to $Q^0$ and call its reached marginal $Q^1$. By contraction its entropy relative to $P_D$ of `p-entropy` is at most (AV20). In each of the sixteen cells take a concentric cubical array leaving $3i^{110}$ reached steps of margin. Keep the joint marginal on the unused links, and the marginal in each array, making these seventeen lists independent. In the designated unreflected array also glue the overlapping time pieces of `p-entropy`, now with their own marginals under $Q^1$. Denote the resulting law by $Q^2$. Its entropy relative to Haar, with the sign convention of `p-entropy`, is at least $h(Q^1)$ by subadditivity and conditional subadditivity. We claim
$$
      D^{-4}\mathcal H(Q^2\mid P_D)
                \le 16D^{-4}\log c_B + C i^C/D + C e^{-c i^2}.                \tag{AV21}
$$

For the energy comparison, the upper bound in `p-mandatory` bounds $A_D$ above by the sum of the local readings of `p-local` plus $D^4 e^{-c i^{24}}$ on **every** field. Away from the ends of the arrays these readings have the same means under $Q^1,Q^2$. For the lower bound under $Q^2$ only the interiors of the sixteen arrays need to be sparse. Indeed, on these interiors the bad-plaquette count in a box of side $i^{100}$ follows from `p-forward` with local completion inside the corresponding cell, and (AV19) for this local probability on a fixed-size cube followed by `p-sparse`. For reflected cells apply the inequality to the reflected microscopic argument, using reflection invariance of the comparison law. No reflection covariance of the sampling functions is required. Boxes at a time join can use the two individual piece bounds. A union bound over $e^{C i}$ placements still costs $O(e^{-c i^2})$.

On this event apply the boundary modification in `p-entropy` separately inside each array. Choose a boundary in an interior collar and use `p-fill` for the failures near it. For detail, the cubes merged around bad plaquettes meeting the boundary have side $O(i^3)$, since before reaching that size a merging cluster is contained in one box of side $i^{100}$ and its side is bounded by a constant times its count. The sum of the changed volumes is at most $C D^3 i^C$. On each resulting boundary take the small-link frames in `p-fill` and set the links between all these smaller cubes to identity in the extended frames. This gives one sparse torus. Every change is in the discarded margins or adjacent collars. The Lipschitz bound for the last noise costs at most $C D^3 i^C$ in the log density, including **all** unused links regardless of their original values. Apply the lower bound of `p-local` on the resulting sparse torus. The omitted readings have the same total polynomial bound. Use $|A_D|\le C i D^4$ on failure. Subtraction gives (AV21). This comparison uses the same reached torus on both sides, so its extensive constant cancels.

Place the translates in `p-division` only in the middle half of the designated array. Their number is still comparable to $(D a_i)^4$. At this fixed $i$, the law on the stencils of that array agrees with the selected computation up to $O(e^{-c i^{3/2}})$ by `p-forward` and (AV20), using equality of the microscopic marginal and local completion separately under each law. Their means away from the divisions are the selected means, up to that error, by translation invariance and the selected version of `p-exterior`. The entropy inequality and analytic interpolation of `p-division` apply with (AV21), since $a_i^{-4}D^{-4}\log c_B=O(1/B)$ and $a_i^{-4} i^C/D=o(1)$. We only need $o(1)$ from this interpolation. The proof of `q-recovery` now applies with the measured overlap inside this array. To compare the overlap with a selected prediction, use `p-exterior` for the **fixed** packet and keep the whole overlap as the exterior argument. Average over its independent forward seeds after localisation. All the overlap inputs are inside the designated array and separated from the packet. Translation to the chosen origin is justified at fixed $i$ by the bounded-window invariance of the preparation. For the upper bound use the selected one-face identity and strong continuity at positive clearance. This proves recovery under $\nu$ in a box of physical side $O(L^{(3+1/10)i})$. The removal of thickness and (AV5) therefore apply to each prescribed state.

<a id="av-large-measure"></a>*Uniformity of the measurement on the recovery box.* The factor $c_B$ in (AV19) is harmless for the annuli. On the whole recovery box one cannot drop $\exp(C B^3)$ from the sixteen-copy comparison in [the measured kernel (8)](../Archive/02-Reconstruction/YM4_Measured_RG.md#a-kernel-on-the-microscopic-observations). Here are scales which allow that cost.

Use $\ell=8k$ for recovery in place of $k+\lceil C_5\log k\rceil$, and for the measurement use $j$ rounded from $L^{\ell/3}$. These choices only require $K$ sufficiently large at fixed $k$. The spatial computation from the microscopic row has no dependence on $\ell$. On an unselected comparison cube for the two target regions choose the error in (8) to be $C\exp(-c j^{40})$, with neighbourhoods of radius $\rho'_j=j^{20000}a_j$. We detail the enlargement of the powers. It concerns locality and counts only.

1. In [the local reverse comparison](YM4_Local_RG.md#sampling-with-independent-spatially-located-variables) at index $m\ge j$ use $p=m^{40}$ instead of $m$ in the *geometric* powers. Keep the strength, $b_m=m^{1/64}$ with compatible rounding, and all local regularity thresholds unchanged. The count with $p^3$ failures in boxes of side $p^{100}$ costs at most $\exp(-c p^3/b_m^3)$ after the position count, since $b_m\gg\log p$. A component changes at most $C p^{12}$ links and its lower coefficient costs $\exp(-C p^{13})$, absorbed by the truncation at $p^{24}$. Its diameter is $O(p^{27})$. The $p^{30}$ interaction range fits the $p^{45}$ bands, and there are $c p^{15}$ bands. The regular Hessian bounds use fixed local boxes and are unchanged. The two-band covariance comparison pays a polynomial in $p$ before its exponential. The sum of the one-step replacement errors with $p^{60}$ blocks is at most $\exp(-c j^{60})$, with range $O(j^{2400}a_j)$. The volume of the comparison cube used here is at most polynomial in $j$ in physical units, hence the position counts at step $m$ are at most $\exp(Cm)$. All the indicated boxes fit.
2. In the *forward* simulation of the display truncate at radius $m^{60}$. This costs $O(\exp(-c j^{60}))$ on the whole path by `p-forward`. The corresponding single flag now uses only $O(j^{61})$ reached steps, so the calibration on the cube of side $2j^{400}a_j$ in [the measured comparison](../Archive/02-Reconstruction/YM4_Measured_RG.md#calibration-and-simultaneous-bounds) is unchanged. In particular the enlarged reverse construction of 1 is **not** used on this calibration cube. There one needs only the arbitrary polynomial single-flag accuracy of the original proof. Enlarging the forward truncation changes that probability by less than any inverse power, by the drift estimate. In the reverse representation the dependence of each display and its flag is now at most $j^{2500}$ reached steps.
3. Use $\lceil j^{40}\rceil$ candidates of width $j^{5000}$ with like gaps in radius $j^{5100}$. The input margins in the exchange can be taken to be $j^{2600}$. On separated candidates the forward single-owner argument and the mixed chessboard bound still give $j^{-Nh}$ for $h$ specified failed candidates. Choose the single-owner power after the polynomial count of positions in a candidate. The error of transfer to the reverse construction is $O(\exp(-c j^{60}))$ **once**. Thus the factors $2^{\lceil j^{40}\rceil}$ and $j^{2h}$ in the two-copy argument are absorbed. The resulting exchange costs $O(\exp(-c j^{40}))$, also after summing over all positions. The range $j^{1200}$ of the local log density fits inside the common collars. The two enlargements by $j^{5200}$ and the sampling margins fit in $\rho'_j$.
4. One can cap and round the scalar readings **at calibration**. On the short cube the unscaled averaged readings have polynomial second moments by the second-moment bounds of [the weak readings calculation](../Archive/02-Reconstruction/YM4_Weak_Wilson_Readings.md), including the equal-time bound for the independent graphs. The rescalings for the local decisions are polynomial. Cap at a sufficiently large power of $j$ and charge a cap failure to the single-owner probability, increasing this power after the number of scalar inputs of one owner is fixed. Smooth the inputs as in (8) and round before that smoothing with error a sufficiently small inverse power, choosing partition boundaries at continuity points of the limiting laws. The change in the law of all inputs to one owner is bounded by the sum of the errors times the first norms of the derivatives of the smoothing densities. It too can be charged to that single flag, using a common draw at every reuse. This gives the prescribed finite alphabet before passing to the selected estimate, without summing a polynomial error over the macroscopic array.

For the sixteen-copy comparison choose a cell whose side $B$ is a fixed multiple, up to rounding, of $L^{(3+1/10)\ell}$. In the logarithm the cost is now at most $C L^{(9+3/10)\ell}-c j^{40}/16$, which tends to $-\infty$. The lattice neighbourhoods stay on the respective sides, and the two raw targets may be enlarged to a ball and a surrounding cubical box with a ball removed, times intervals. Both have simply connected cubical enlargements. Thus the squared-loss argument in `lem-germ` applies with error $o(1)$. The total number of measured entries and their alphabet sizes are bounded by $\exp(Cj)$ and the time support has half-width $O(\ell^C a_\ell+\rho'_j)$. Even $j^2$ times this width is $o(g_k)$. The analytic argument in `lem-comm` therefore has the required room.

Apply `lem-field` and `lem-physical` directly in the selected probability space. They use only the one-face identity, the recovery just proved and the fixed-region measured comparison for this preparation. In particular the bounded predictions are dense in the physical row space, and the same space represents the limiting finite words. Applying `lem-comm` to their approximating tables gives (H1) for the prescribed $\xi$, under the sharp reading and local comparison inputs above. No continuity of a fibrewise conditional expectation as a function of $\xi$ has been used.

### The ring estimate from one reached level

This is a second way to get the decay in the rings. It uses [the conditional decay](../Archive/03-Conditional-prediction/YM4_Conditional_Decay.md) and the spatial bridge, and neither Core's steps nor `est-mass`.

*Setting.* Work at finite cutoff. Fix the observations $T$ and an exterior value $e$ beyond $br$.
Write $P$ for the conditional law given $T$, and $Q$ for that given $(T,e)$. Use regular conditional
laws throughout, with estimates on the specified regular values up to null sets. For `est-R` the
observations here must include the case $T=C_i$ alone. Extra cells will be added during the induction.
Let $I=I_r$ be the field in the ball of radius $r$ and $\delta=b^{-\kappa}$. For any record $U$ put
$$
 D_\delta(Q_U,P_U)=\sup_{|f|\le1}
 \left\{(Q_U-P_U)f-\delta P_U|f|\right\}
 =\int (|dQ_U/dP_U-1|-\delta)_+\,dP_U .
$$
Add the singular mass of $Q_U$ if present. The equality follows by choosing the sign on the excess
set. This quantity contracts under a common probability kernel and is jointly convex. If it is at
most $t$, the set $|dQ_U/dP_U-1|>2\delta$ has $P_U$-mass at most $t/\delta$ and $Q_U$-mass at most
$(1+\delta)t/\delta+t$. We use this loss only at the end.

*Surfaces.* Take two surfaces at $2r$ and $3r$, with their cell neighbourhoods separated by at
least $cr$. Both surround $I$. The comparison for the bulk must consequently allow an inner
radius $4r$ and outer radius of order $br$. A fixed change in this ratio is harmless in a power
bound with strict exponent slack. Let $V_i$ be a reached field, $u=b^{-C_1}r$, $v=b^{-C_1}u$,
with $v/a_i$ a large power of $b$. Write $X_s=(R_s,a_s)$, where $R_s$ records in order

* the microscopic cells of side about $u$ covering the surface near the known links or tube,
* the sheet of reached links within distance $v$ of these cells, grouped into cells of side about $v$.

The remaining surface links of $V_i$ form $a_s$. Include the local randomisation in the underlying
probability space. There are $O((r/u)^2)$ near cells and $O((r/v)^2)$ sheet cells in this geometry.
The two records are neither functions of $I$ nor assumed to recover $I$.

<a id="lem-seal"></a>**Lemma `lem-seal` (two surfaces).** Let $H_s$ be measurable on $R_s$ at fixed
$T,e$. Write $U_1=I$, $U_2=(I,1_{H_1})$ and
$$
 \eta_s=\|Q_{U_s,X_s}-P_{U_s\mid X_s}Q_{X_s}\|_1,
 \qquad
 t_s=\sup_{|f|\le1,\ f=0\ {\rm on}\ H_s}
 \{(Q_{X_s}-P_{X_s})f-\delta P_{X_s}|f|\}.
$$
Here $\|\cdot\|_1$ is total variation mass. Then
$$
 D_\delta(Q_I,P_I)\le
 \sum_{s=1}^2(\eta_s+t_s)+P(H_1\cap H_2)+Q(H_1\cap H_2).
$$

*Proof.* Split a function $f(I)$ bounded by one on $H_1^c$, $H_1\cap H_2^c$ and $H_1\cap H_2$.
In the first integral replace the $Q$-kernel given $X_1$ by the $P$-kernel, at cost $\eta_1$.
Apply the definition of $t_1$ to $1_{H_1^c}P[f\mid X_1]$. In the second do the same with
$1_{H_2^c}P[1_{H_1}f\mid X_2]$, at cost $\eta_2+t_2$ besides the term with coefficient $\delta$.
The two terms with this coefficient sum to at most $\delta P|f|$ by conditional Jensen.
Bound the last integral by the two intersection probabilities. Take the supremum. $\square$

Exact separation makes $\eta_s=0$ if the second surface also separates the first record from the
exterior. Independence of $I$ alone at each surface does not justify the second replacement.
For reached surfaces these two comparisons require proof. See `lem-local`.

*Flags.* A *flag* at a point $z$ and a level $i$ is an explicit local event of the field near $z$ at this
level, such as a plaquette of $V_i$ above
the threshold of `lem-single`, or a failure of the comparison with the bridge. A flag of the known data $T$ is
such an event for the known links. Let $1_z(T)$ be its indicator.

*The weight of the data.* For a ring $\varrho$ of radius $r$ about $y$, use the two surfaces above.
Each cell $Q_j$ of either record has $N_j$ nested rings of ratio $b$ out to a shell $\Sigma_j$.
Include also the rings for the cells of side $h_0a_i$ covering the known row in the ball of radius
$\frac12br$. These smaller rings are the *children* of $\varrho$. Count occurrences, including their
cell indices. Call a pair disjoint when the regions used for the finer variables, including their
remaining collars, are disjoint after the common coarser variables have been fixed. Require this
for every pair from different surfaces. The *own levels* of $\varrho$ have meshes between $b^{-C}r$
and $r$, with $C$ large enough to include the common collar levels of its children. A ring has at
most $A$
possible flags at its own levels, including its collar, and at most $K$ children. $A$, $K$ and $B$ are fixed
powers of $k$. For $p>0$ define recursively
$$
  \tau^p_T(\varrho)=\min\Big\{1,\ \sum_{z\text{ in
  }\varrho}(1_z(T)+p)+B^2\sum_{\varrho',\varrho''}\tau^p_T(\varrho')\,\tau^p_T(\varrho'')\Big\},
$$
where the first sum is over the flags of $\varrho$ at its own levels, and the second over the pairs of
disjoint children.

*Bad plaquettes.* A bad plaquette, above a fixed threshold, has an influence up to $k^{30}$ meshes. This is
more than the size of a ring at this level, but it is only the ratio of a bounded number of generations. So a
bad plaquette at the level $i$ is counted as a flag at the own levels of all rings with $a_i\ge k^{-31}r$ that
contain it, and the collar of a ring extends to the distance
$k^{30}a_i$ for these flags. A detected flag makes the weight one. Undetected field flags still
require a probability bound. Include at least one location in the first sum, with zero indicator
if necessary. Let $A,K\ge1$ also bound the number of shell checks and cell indices respectively.

<a id="lem-perc"></a>**Lemma `lem-perc` (adding data).** Use a finite tree. Given $T$, consider an
extension $T'$ by observations. Suppose the following hold recursively under the conditioning used
at the root and after each exposure of common levels.

* If $T$ has no flag at the current own levels, the probability of any new flag there or of failing
  the required collar regularity for the next exposure is at most $A p'$.
* On regular common levels the two child weights for a disjoint pair depend on independent finer
  variables given these levels. Each child has the stated hypotheses again with the inherited
  conditioning. This includes the dependence of a flag on the **data** used to define it.

Then $\mathbb E\tau^p_{T'}(\varrho)\le\tau^{p+A p'}_T(\varrho)$. For two disjoint children and
possibly different extensions on their respective regions, the expectation of the product on
regular common levels is bounded by the product of the corresponding bounds, provided the same
hypotheses apply to the two extensions jointly.

*Proof.* If the right side is one there is nothing to prove. Otherwise bound the weight by one
on the exceptional event. On its complement retain the deterministic sum of $p$'s and the pair
sum. For the pair sum condition on the common levels, dropping any further restriction on the
finer variables before factorising. Apply the inductive bounds to the factors. The increase from
$p$ to $p+A p'$ at the current locations covers the exceptional probability. The same conditional
factorisation proves the product assertion. If $T$ is empty with no flags and $4AB^2K^2 t\le1$,
then $\tau^t_\emptyset\le2At$ at every depth, by $At+B^2K^2(2At)^2\le2At$. $\square$

The independence here concerns the variables left after fixing the common levels. A flag defined
by a posterior probability given the entire prefix need not be a function of its local part.

<a id="prop-rings"></a>**Proposition `prop-rings` (conditional induction).** Put
$p_m=p_1^*+m A p'$ at height $m$ above the leaves, with $p_1^*>0$ the initial allowance.
Write $S=\sum_{\rho,\rho'}\tau_T^{p_m}(\rho)\tau_T^{p_m}(\rho')$ over disjoint children.
Use fixed powers of $k$ for the counting constants and inverse thresholds, with $\max N_j$
bounded independently of $k$. Assume the following at each node for admissible $T$ and exterior
$e$ regular in its collar. Use the trivial bound $D_\delta\le2$ when $\tau_T^{p_m}=1$.

* **Separation.** $\eta_1+\eta_2\le p'$ in `lem-seal`. For each prefix $T_j=(T,Q_{<j})$
  on one surface the cell, its successive shells and the exterior form a Markov chain given $T_j$.
  At two cells on different surfaces, conditional on both prefixes and outer shells, the two cells
  have the product of their respective own-prefix, own-shell kernels, under both $P$ and $Q$.
  Include stencils in these shells. This last assertion follows by factorisation of the plaquette
  and seed law for disjoint domains when every observed factor belongs to one domain or its
  complement given the shells. For a child the incoming state must be contained in its inner
  record and the outgoing shell a marginal of its exterior, with the regularity required for the
  child comparison determined by that shell.
* **(F)** Apply `lem-perc` to the child extensions $T_j$ under both $P,Q$, including the product
  assertion for prefixes on opposite surfaces, with probability at most $A p'$ of irregular common
  levels. At each cell with unflagged child data, intermediate shells are irregular with probability
  at most $A p'$ given $T_j$, and the final shell with probability at most $A p'$ given $T_j$
  or $(T_j,e)$. If a child data flag makes its weight one the cell may be charged in full.
* **(B)** Given the prefix $R_s$ let $\nu_s$ be the same reference kernel for the bulk under
  both laws. For $L=P,Q$ require
  $$
     \mathbb E_L D_{\delta/32}(L_{a_s\mid R_s},\nu_s)
       \le p'+B_0^2 S .
  $$
  This allows averaging the exceptional mass of the held links. $B_0$ must be fixed independently
  of the final multiplier $B$.
* **(K)** Set $\epsilon_j$ equal to the product of the tolerances of the $N_j$ rings of cell $j$.
  On each surface $\sum_j\epsilon_j^2\le\delta^2/(\log k)^2$.

Choose $B$ sufficiently large compared with $B_0$ and $\delta^{-1}$, and $p'$ sufficiently small
that $C(1+K^2 A\delta^{-2})p'\le p_1^*$, using worst values over nodes. Here $p'$ can be any
fixed inverse power of $k$ subject to that inequality. Then
$$
             D_\delta(Q_I,P_I)\le2\tau_T^{p_m}(\varrho).
$$

*Proof.* Ignore the trivial case $\tau_T^{p_m}=1$. All constants below are independent of the
height. On a surface use the prefix kernels $P_j,Q_j$ of cell $j$ under $P,Q$ and put
$$
 \pi_j=\min\{1,\sum_{\rho\ {\rm of}\ j}\tau_{T_j}^{p_{m-1}}(\rho)\}.
$$
Use at least one child per cell, and empty records at a bulk-only leaf. We give the density
argument for dominated kernels, as required for the likelihoods in `lem-chain`. Shared fixed
coordinates are removed before taking densities.

*One cell.* For a regular terminal shell $\sigma$ the conditional cell law relative to $P_j$
has density $w(q,\sigma)$ satisfying
$$
   \int (|w(q,\sigma)-1|-\epsilon_j)_+\,dP_j(q)\le C\pi_j .
$$
Indeed the induction bound passes to the incoming state by marginalisation and to a regular
outgoing shell by averaging over the corresponding exteriors. To concatenate, use the centred
identity for a Markov chain given $T_j$,
$$
 w(q,y)-1=\int (w(q,x)-1)(w(x,y)-1)\,dP(x\mid T_j).
$$
Clip the second factor at its ring tolerance $\delta_2$. Its discarded part costs at most
$4\tau_{T_j}^{p_{m-1}}(\rho)$ in $L^1(P_j)$, since $\int|w(q,x)-1|\,dP_j\le2$ for each $x$.
Clip the first at its previous product tolerance. The additional cost is bounded by $\delta_2$
times the previous excess plus $2\delta_2 A p'$ for irregular $x$. The retained integral is
bounded by the product of tolerances. Iterating proves the claim since $A p'\le p_1^*$.
Averaging the terminal kernel given $(T_j,e)$ using (F) gives, with $w_j=dQ_j/dP_j$,
$$
 c_j=\max(-\epsilon_j,\min(\epsilon_j,w_j-1)),\qquad
 h_j=w_j-1-c_j,\qquad P_j|h_j|\le C\pi_j.
$$
If $\pi_j=1$ these bounds follow from the trivial $L^1$ bound. No pointwise bound on $h_j$
is used.

*One surface.* Put $d_j=\min(1,|h_j|)$, and $H_s=\{\sum_{j\in s}(\pi_j+d_j)>c\delta\}$
for a sufficiently small constant $c$. This is an event of the prefix record $R_s$ at fixed $T,e$.
Under $P$ use the martingale differences $c_j-P_j c_j$, under $Q$ use $c_j-Q_j c_j$. Indeed
$$
 |P_j c_j|\le C\pi_j,\qquad
 |Q_j c_j-P_j c_j|\le\epsilon_j(\epsilon_j+C\pi_j).
$$
Both differences are bounded by $2\epsilon_j$ everywhere. By Azuma and (K) their respective sums
exceed $\delta/64$ in absolute value with probability at most $2e^{-c_0(\log k)^2}\le p'$.
On $H_s^c$, $|h_j|=d_j$, and
$$
 \left|\log\prod_j w_j-\sum_j c_j\right|
   \le C\sum_j(d_j+\epsilon_j^2).
$$
Consequently on $H_s^c$ the prefix ratio lies within $\delta/8$ of one except on a common set
of $P$- and $Q$-mass at most $p'$ (take the event that the ratio fails). Both estimates use
the original filtrations without conditioning on success.

For the bulk, if $D_\lambda(L,\nu)=d$, the measure $L$ differs in variation mass by $d$ from
a measure between $(1-\lambda)\nu$ and $(1+\lambda)\nu$, by clipping the density.
Apply this to both bulk kernels, retaining the respective prefix laws. On the good prefixes the
ratio of the clipped joint measures lies between
$(1-\delta/8)(1-\delta/32)/(1+\delta/32)$ and
$(1+\delta/8)(1+\delta/32)/(1-\delta/32)$, hence within $\delta$ of one for large $k$.
Undo clipping in the variational definition of $t_s$ at cost at most twice the sum of the
integrated excesses. Thus $t_s\le C(p'+B_0^2 S)$ by (B).

*Two surfaces.* Take $j$ on one surface and $l$ on the other. For a regular outer shell its
cell kernel $K_j$ satisfies
$$
 K_j d_j\le(1+\epsilon_j)P_jd_j+C\pi_j\le C'\pi_j
$$
by the first cell bound and $0\le d_j\le1$. This also holds for $\pi_j=1$ without regularity.
Under either $L=P,Q$, condition on both prefixes and both shells. By separation, then (F)
for the marginal probabilities of irregular shells,
$$
 L[(\pi_j+d_j)(\pi_l+d_l)]\le C L[\pi_j\pi_l]+CAp'.
$$
Only now expose the common levels to bound the last product. On regular levels `lem-perc`
bounds its expectation by the sum over child pairs from $j,l$ of the products with $T$ in
place of the two prefixes and $p_m$ in place of $p_{m-1}$. On irregular levels use one.
Consequently
$$
 L(H_1\cap H_2)\le C\delta^{-2}(S+K^2 A p').
$$
Here each cross pair is counted in $S$ with its occurrence indices. No product of probabilities
of whole surface events was assumed. Combining with `lem-seal` gives
$$
 D_\delta(Q_I,P_I)\le C(1+K^2 A\delta^{-2})p'
                   + C(B_0^2+\delta^{-2})S\le2\tau_T^{p_m}(\varrho).
$$
The proof includes empty prefixes at a leaf, where there is no intersection cost. $\square$

*Passage to `est-R`.* This requires `lem-perc` from empty data to $C_i$ and a negligible marginal
probability of an irregular exterior collar. Average the conclusion in $e$ given $C_i$, charging
irregular collars by two, then in $C_i$. The resulting joint excess against the conditionally
independent product is bounded by $4A(p_m+A p')$ plus twice the collar probability when the smallness
condition of `lem-perc` holds. Project to the endpoint shells, using a fixed enlargement to include
their widths. The tail conversion in `lem-seal` costs $O(\delta^{-1})$ once. Taking a strictly
smaller exponent in `est-R` absorbs the factor two in the threshold. Arbitrary inverse powers
require the two initial probabilities and $p_1^*$ arbitrarily small in powers of $k$, with
the polynomial constants and depth controlled. This argument does not transfer an estimate
given all observations to one given only $C_i$.

<a id="lem-count"></a>**Lemma `lem-count` (bad rings at many scales).** Assume `est-R` and the
single-path assertion of `q-paths` for the local events below. Let two paths be independent
given all observations $\mathcal D_j$. At each $i$ let $B_i$ denote failure of at least one of
the four bounds $|w_i-1|\le b^{-\kappa}$ in `lem-chain`. Then for every $q$, for sufficiently
large $k$, $\mathbb P(\bigcap_{i\in J}B_i)\le k^{-q|J|}$ for each specified set $J$.

*Proof.* Use the [two-path argument](../Archive/03-Conditional-prediction/YM4_Sparse_Conditional_Decay.md#an-identity-for-two-paths-with-common-observations)
with the interval observations above. Keep the original normalisation
$$
 P_i(x,dc\,dy)=\mathcal L(C_i,X_{i+1}\mid X_i=x),\qquad
 Q_i(x,dc\,dy)=\mathcal L(C_i\mid X_i=x)\mathcal L(X_{i+1}\in dy\mid C_i=c),
 \qquad w_i=dP_i/dQ_i .
$$
Multiplication by separate endpoint functions preserves the cross ratio but can change every
bad event. Let $D_i=\{|w_i-1|>b^{-\kappa}\}$ and $u_i(x)=Q_i(x,D_i(x))$. By `est-R` the
original failure has probability at most $k^{-q_0}$ and $u_i(X_i)>k^{-q_0/2}$ has probability
at most $k^{-q_0/2}$. Both are events of the local ring variables. The single-path input is
that intersections of either kind on specified positions have probability at most $k^{-q' m}$
for $m$ positions and arbitrarily large $q'$ on taking $q_0$ large. Each original copy has this
law. A marginal bound alone does not give this assertion.

It remains to treat $m$ specified crossed failures with both original ratios good and both
$u_i$ small. In the one-path law replace the $m$ transitions by $Q_i$ and call the resulting
law $Q$. The original density is $L=\prod w_i$ over these positions. Put
$Z=Q[L\mid\mathcal D_j]$. Relative to the law of two $Q$ paths sharing observations sampled
from $Q$, the original pair density is $L_1L_2/Z$ on $Z>0$. For the specified event $H$ its
conditional numerator is at most both $Z^2$ and $4^m Q_{\rm pair}(H\mid\mathcal D_j)$.
The geometric mean and Jensen give the bound $2^m Q_{\rm pair}(H)^{1/2}$.

Under $Q$ the path segments between replacements are independent given the observations,
because the replaced kernel factors at fixed $c$. Retain alternate replaced positions. Exchange
whole segments between the copies so each retained crossing is on the first path. No segment
gets conflicting assignments. Drop the other restrictions except small $u_i$ on the incoming
states of that path. In its forward law each retained failure then costs at most $k^{-q_0/2}$.
This gives $2^m k^{-q_0 m/8}$ in the original law. Classify each position by an original failure,
a large $u_i$ (specifying the path), or a specified crossed failure of the remaining kind.
One class occupies a fixed fraction of $J$. Sum over the exponentially many assignments and
choose $q',q_0$ large. $\square$

<a id="lem-averaged-rings"></a>**Averaging the cell estimates before the induction.** There is a way
to avoid the uniform exterior in the probabilistic part of `prop-rings`. The point is to use
the *relative* estimate (2) of the [Wilson shell calculation](../Archive/04-Wilson-RG/YM4_Wilson_Shell_Decay.md#two-local-comparisons)
on a bounded number of microscopic annuli. The large enlargement in its weighted estimate
(3) is unnecessary here. All statements in this argument are at finite cutoff.

Write
$$
 {\cal E}_\lambda(A,B\mid T)
 =D_\lambda\big(P_{A,B,T},P_T P_{A\mid T} P_{B\mid T}\big).
$$
This averages the excess over both $T$ and the outer endpoint. Suppose we have a chain as
in `lem-chain` with a bounded number $N$ of selected microscopic annuli. Allow other intervals
and endpoint observations as well. Each datum must be carried by one interval with its incident
shells or an end region, using disjoint interiors and independent local seeds. The selected annuli
may be on one arm about $A$, or on two arms about $A,B$ whose outer balls are disjoint, with
the intervening region a single unselected interval. Indeed the plaquette factors inside the two
balls are independent given their boundaries, and integration of the intervening field gives a
single factor of the two boundaries and intervening observations. Reverse the second arm.
In either orientation the one-interval ratio is the same. Suppose

* for each selected interval the one-interval ratio using **only** its own observations lies
  within $\delta_i\le1/4$ of one except with probability $p$ under both laws of `est-R`,
* on each arm the supports including the stencils at every other selected position have a
  spare gap of radius ratio at least $c b$ to the next retained position, in the range of (2).

Then for $1\le m\le N$ and any fixed $D$, putting
$$
 \gamma=\max_{|J|<m}\prod_{i\notin J}\min(1,4\delta_i),
$$
we have, when $\gamma\le1/2$,
$$
 {\cal E}_{4\gamma}(A,B\mid T)\le C_N p^{m/64}+C_{N,D} k^{-D}. \tag{AR}
$$
Here $T$ includes all observations, including the endpoint observations. The endpoints are
local to their own end regions. All estimates use the same unselected law. In the index
window of `q-paths` the constants in (2) must be uniform in the finer cutoff.

*Proof.* For events on a specified separated sublist in one arm, (2) and the plaquette Markov
property give $\mathbb P(\bigcap_{i=1}^h A_i)\le 2^{h-1}\prod_i\mathbb P(A_i)+C_{N,D}k^{-D}$.
Indeed the first event is inside one cube and all the others outside a larger concentric cube.
Integrate the interiors given the two raw boundaries and use (2), enlarging by fixed factors for
rounding. Iterate. Private seeds can be integrated first. This applies to both original failures
and $u_i(X_i)>\sqrt p$ in `lem-count`. The latter has probability at most $\sqrt p$ by the
product-law bound. In a set of $m$ failures of the four-ratio condition, one of the six classes
in `lem-count` occupies at least $m/6$ positions. For either single-path type retain one arm
and alternate positions, leaving at least $m/24$. For a specified crossing class of size $h$ the
kernel replacement in `lem-count` costs $2^h p^{h/8}$ directly. Summing the bounded number of
choices gives $C_N p^{m/64}+C_{N,D} k^{-D}$ for at least $m$ failures. This argument uses
no independence after conditioning on a prefix.

Condition on all observations and the unordered pairs of the two paths, including endpoint
variables. The two alternatives for the relative end labels have probabilities $(1\pm d)/2$
with $|d|\le\prod_i\sigma_i$ by `lem-chain`. On fewer than $m$ failures this is at most
$\gamma$, since a good cross ratio has $\sigma_i\le 4\delta_i$. For any $0\le H\le1$ of
$(A,B,T)$ the conditional means for using the same and opposite copies differ by at most
$2\gamma/(1-\gamma)$ times the latter mean. The failure count is invariant under all swaps.
On the remaining unordered pairs use the bound one. Integrating gives both one-sided excess
bounds, since opposite copies have precisely the product law given $T$. Their sum gives (AR).
The distinction from a bound on variation alone is essential here. $\square$

*One surface suffices for these averaged estimates.* Let $R=(Q_j)$ be ordered cells on a
surface, $E$ the exterior and $T$ the original observations. Suppose the one-arm applications
give $\mathcal E_{\epsilon_j}(Q_j,E\mid T,Q_{<j})\le r_j$ with $\epsilon_j\le1/4$. Then
for $0<\delta<1/2$ and $\sum\epsilon_j^2\le\delta^2/(\log k)^2$,
$$
  {\cal E}_{\delta/8}(R,E\mid T)
     \le C\sum r_j+C_D k^{-D}. \tag{AS}
$$
Indeed write $P_j$ for the conditional cell law at the prefix and $Q_j^e$ for its law
also given $E=e$. Clip the latter density relative to $P_j$ to $1\pm\epsilon_j$, dropping
singular mass, and normalise. The new kernel differs from $Q_j^e$ by at most twice the
original excess in variation mass. Replacing from last to first costs at most $2\sum r_j$,
since all earlier cells still have their original joint law with $T,E$. The resulting
joint density relative to $P_{T,E}P_{R\mid T}$ is a product of ratios $1+d_j$ with
$|d_j|\le3\epsilon_j$ and $P_j d_j=0$. Under the new kernels the means are $P_j d_j^2$.
For large $k$, $\log(1+d_j)=d_j+O(\epsilon_j^2)$, and Azuma under each law bounds the
exceptional mass by $C\exp(-c(\log k)^2)$. The reference product in (AS) remains the
original one throughout. This proves (AS) without a change of measure at a stopping time.

In particular take $m=128$, $p=k^{-q}$ and $D>2q$. Each cell costs at most $C k^{-2q}$.
For $N_j\ge C_1-O(1)$ near-cell rings at tolerance $b^{-\kappa}$, (AR) gives
$\epsilon_j\le C_{N_j}b^{-\kappa(C_1-O(1)-127)}$. With $\kappa>1$, increasing the fixed
$C_1$ makes (AS) applicable to $O(b^{2C_1})$ cells. Use $2C_1$ in both places for the
sheet, subject to the stencil condition. The power $q$ may then exceed all fixed polynomial
counts. The factor $k^{-2q}$ pays for this count at each step of the induction.

*The mean in the bulk.* For `lem-pair` apply (AR) on both arms to the two cells with
the observations there, including $e$ in the intervening or endpoint data as appropriate.
At scaled separation $D_{jl}$ each arm has $\log_b D_{jl}-O(1)$ rings. Thus (AR) gives the
pointwise part $C b^{C_*}(1+D_{jl})^{-2\kappa}$ plus a remainder of integrated mass
$C k^{-2q}$, already averaged in the prefix and $e$. This assertion is for the joint law
relative to its conditional product. For insufficiently many rings use the direct bound
$2m_l$ in `lem-pair`, increasing $C_*$ by a fixed amount. For the mean use one arm to
$E$, obtaining the pointwise part $Cb^{C_*} R^{-\kappa}$ plus the same integrated cost.
Indeed the excess is exactly the variation cost of clipping the joint density. Integrating
against $Y_l$ gives the increment and mean estimates there with the remainders averaged
over the original observations and exterior. The clipping of the Doob differences and the
concentration bound in `lem-pair` work conditionally, and their right sides can now be
integrated. Consequently the total exceptional contribution from the chains is bounded by
a fixed polynomial times $k^{-2q}$. Only local one-path events have been multiplied.
In particular this version does not require disjoint dependencies of posterior weights
on concentric rings or a uniform bound for simultaneous flags given the exterior.

*Scope of the argument.* The recursion uses (2) only in its indicated window. It needs
the one-interval input for the geometries encountered, including the base of the induction.
The one-surface step still requires a joint comparison for the bulk and separation from
the interior in the presence of the observations. These are questions about the law of
the reached field, not consequences of (AR).

<a id="lem-sampler-cut"></a>**A separating surface from the local reverse draws.** Here is the
joint comparison needed for (AS) in the microscopic version of the argument. Use a fixed
compatible period, and an index $i$ in the window of the local Wilson comparisons. All sets in
this paragraph are in a box of diameter polynomial in $i$ in units of $a_i$. Write
$w=i^\epsilon a_i$ with any sufficiently small fixed $\epsilon>0$. Errors called negligible
are $O_D(i^{-D})$ for every fixed $D$. Use $V=V_i$ with the full link variables. Take $T$
to be a deterministic list of microscopic coordinates. Include only the outer boundary in $E$.
All kernels in this argument are probability kernels on finite lattices.

*Local draws in both directions.* There is a law within negligible variation of the joint
history on the box, in which $V$ has its original law and the microscopic links are functions
of $V$ and independent block variables $Z$, within distance $w$ of the requested links. For
a deterministic sublist $Z_0$ one can recover its joint law with the history by a kernel
from the history within distance $2w$ of its blocks, up to negligible variation. In particular
if $W_0$ is a reached patch, then the joint record $(V_{W_0},Z_0)$ in this law, together with
all the microscopic links in the box, agrees up to negligible variation with a randomisation
of the microscopic field within $4w$ of $W_0$ and the selected blocks, retaining those same
microscopic links.

To see the last assertion, use the construction of `p-sample`, retaining the intermediate
coordinates. In the first $O(\log i)$ levels use block sides a small constant times
$i^\epsilon(a_i/a_j)^{1/2}$ in level-$j$ units, stopping at $a_i/a_j\ge i^{160}$.
The one-step estimate for such blocks is the exchange in the
[polynomial margin comparison](../Archive/04-Wilson-RG/YM4_Packet_Suppression.md#local-comparison-down-to-the-reached-grid)
with prior block coordinates held. In the regular band the held coordinates are deleted
from the Hessian, as in `p-convex`. The two copies have the original marginals, so the
probability of failure anywhere in the polynomial enlargement is negligible by `p-sparse`
and the chord bound. The mandatory components are excluded from this enlargement at their
original radius, before shortening the ordinary interactions. With the prior coordinates
held, the block exchange gives exactly the averaged kernel comparison in `p-step` with
these smaller margins. There are polynomially many required blocks at these levels. At
the remaining levels the original $Cj^{60}$ ranges fit the allocated margins and the
sum of the `p-sample` errors is negligible. Use finitely many colours per level and a
small enough constant in the initial block sizes so the sum of all physical ranges is
less than $w$. Replace transitions from finest to coarsest, and within a transition
from last to first, always integrating the error against the original conditioning law.
Only predecessors of the requested blocks need to be drawn.

Choose a measurable sampling function for each block with an independent uniform variable.
Given the complete drawn history, the conditional laws of these uniforms are a product,
each obtained by disintegrating that block's uniform against its output at the given local
inputs. Indeed this follows by successive integration starting at the last draw. It includes
discrete choices and does not require an invertible transport. The block inputs, outputs and
forest coordinates for the selected draws are local. Apply this posterior kernel to the true
history at the same variation cost. Given the microscopic field, sample the required portion
of the original forward history by `p-forward`. Allocate physical margins proportional to
$w(a_j/a_i)^{1/2}$ at step $j$. The error is bounded by a sum of a polynomial in $i,a_i/a_j$
times $\exp[-c i^\epsilon(a_i/a_j)^{1/2}]$, including all requested levels. It is negligible
uniformly in the depth. This proves the randomisation assertion. The posterior uniforms
must be sampled given the intervening draws. Fresh independent uniforms attached to an
already sampled history would not prove it.

*The cut.* Take a surface strictly between $I$ and $E$, with both endpoints at distance
at least $10w$. Let $W$ be the reached band within $3w$ of it. For every observed raw link
of $T$ within $2w$ of the surface include all its input seeds in $Z_0$ and its reached inputs
in $W_0\subset W$. Enlarge $W_0$ arbitrarily within $W$. Put
$$
          R=(V_{W_0},Z_0),\qquad a=V_{W\setminus W_0}.
$$
The averaged variation distance between the law of $(I,E,T,R,a)$ and the law obtained by
making $I,E$ independent given $(T,R,a)$ is negligible.

Indeed first separate the two parts of $V$ given $V_W$. For two copies sharing $V_W$,
exchange the interior. On the event of `p-mandatory` with no defect in a polynomial
enlargement of the interior by $i^{40}$ sites, all mandatory factors are unchanged. No new
failure is made at the cut since the common band is wider than a plaquette. The ordinary
terms meeting both exclusive regions have absolute sum at most
$i^C\exp(-c w/a_i)$ by the exponential support bound. The comparison is reversible on
the event where both interiors and both enlarged neighbourhoods are regular and the
remote sparse configurations satisfy the component bound. For boxes meeting the exchange
boundary the enlarged neighbourhood can be increased to include all such boxes of
`p-sparse`. Thus the exceptional cost is negligible by the two original marginals. The
conditional normalisers in this exchange are unchanged. Projecting the swapped pair to
one interior and the other exterior proves the asserted separation for $V$ in averaged
variation.

In this product law, conditional on $V_W,Z_0$, the middle observations are fixed.
Every other observation uses variables on its own side and possibly fixed inputs.
The remaining seed sets on opposite sides are disjoint. Conditioning on the two groups
of observations separately therefore preserves independence. Returning to the original
law is legitimate before disintegration. A change of joint law by $\eta$ in variation
changes its conditionally independent product by at most $5\eta$, by marginalisation and
the integrated kernel inequality. This proves the claim. In particular only one surface
is needed, and no independence given a prescribed reached field is inferred.

*Which cells to estimate.* Let $U$ be any raw cover of the $4w$-enlargement in the
randomisation assertion. By contraction of excess under the same kernel,
$$
   \mathcal E_\lambda(R,E\mid T)
        \le \mathcal E_\lambda(U,E\mid T)+O_D(i^{-D}) .
$$
Thus (AS) can be applied by adding raw cells covering $U$. The observations in the recursive
calls are the original raw observations and previously added raw cells. No reverse variable
needs to be used as an observation in a smaller ring. This use of the cover is only for
the marginal of $R$. Replacing $R$ by $U$ in the conditional separation statement would
not follow by contraction.

<a id="lem-centre-record"></a>**Local observations for a group with centre.** A convenient
microscopic observation on a subcomplex $D$ consists of
$$
       C(D)=\big((U_e Z(G))_{e\in D},\ (U_{\partial p})_{p\in D}\big),
$$
where each plaquette product is in $G$ at a fixed corner. One may use the quotient by the
centre even if a different faithful representation occurs in the action. This calculation
uses the Wilson measure of the original group throughout. The coordinates are covariant,
and invariant under arbitrary centre-valued site changes. Retain the full plaquette
products, including on exceptional configurations.

If every component of $D$ is simply connected, $C(D)$ determines $U_D$ up to site changes
in $Z(G)$. Indeed two lifts differ by central edge factors whose ordered product on each
plaquette is one. Integration along paths from component roots gives the site factors.
Equivalently, fixing a spanning tree fixes the lift of all other edges by the plaquette
relations. The choice of representative can be made measurably using a section of the
compact quotient and tree gauge fixing.

Let $T$ be any collection of such coordinates, including individual coordinates from
incomplete patches. Let $E$ use no vertex of $D$, or itself be invariant under centre
changes there. Then
$$
 \mathcal E_\lambda(U_D,E\mid T)=\mathcal E_\lambda(C(D),E\mid T).
$$
One inequality is contraction. For the other, the true joint law of $U_D,T,E$ is obtained
by applying independent Haar centre rotations at the vertices of $D$ to a representative
of $C(D)$, leaving $T,E$ alone. To prove this, average the original Wilson integral over
these site changes extended by the identity outside $D$. The conditional product has the
same kernel. This proof does not require that $D$ be disjoint from the observed region.
It does require simple connectivity or extra cycle data for the cover. No identity between
a $G$ theory and a theory with a different action on the quotient is being used.

In `lem-sampler-cut` the raw cover can therefore be enlarged to a simply connected patch
or disjoint such patches, and (AS) used with the individual coordinates of $C(D)$ assigned
to cells, assigning every plaquette once. The smaller transitions see only local readings
invariant under independent centre changes at every vertex. The same argument applies
to bounded functions of local raw links in `lem-pair` when their conditioning variables
are invariant under these changes, using disjoint enlarged cells for separated endpoints.
It does not apply if one has already revealed unrestricted raw transports between the
two ends of an annulus.

*Initial observations.* There is a microscopic version of the starting reduction which
avoids needing a forward stencil in each of the recursive observations. Take a rectangular
space-time box $D$ containing the layer of `q-recovery` enlarged by $l^{63}a_l$ on all
sides. Its time half-width $w_l$ can be taken of order $l^{63}a_l$. At positive clearance
the packet $F$ is exterior to $D$. Write $f_l=P[F\mid Y]$, $|F|\le1$. Localise the
forward rule on $D$ and average $f_l$ over the seeds. This gives a contraction $h(U_D)$
with $\|f-h\|_2=o(1)$, by `p-forward` and `q-recovery`. Averaging $h$ over centre changes
also gives this conclusion for $C(D)$ since the prediction $f$ from the whole row is
invariant under such changes. More generally one can average over all site gauges when
the packet is gauge invariant.

For the upper bound take the remote row of the upper-bound argument of `q-recovery`
and $k_l=P[F\mid X_{w_l},X_{\rm remote}]$. By the plaquette Markov property
$P[F\mid C(D)]=P[k_l\mid C(D)]$. The same upper-bound argument, using `p-face` and
continuity in the clearance, gives $\|k_l-f\|_2=o(1)$ in the ordered limits. Thus
$\|P[F\mid C(D)]-f\|_2=o(1)$ by projection, and one can sum the squared influences
of adjoining the missing coordinates of $C(D)$ just as in `lem-tube`. They can be
grouped into cells of diameter $O(g)$ when $w_l\ll g$. Recovery with the gap for this
raw layer gives `lem-comm` by the reading replacement of `lem-germ` directly. There is
no need to identify the microscopic observables with limiting sharp fields.

<a id="lem-packet-scales"></a>**Which angular readings can detect a fixed packet?**
There is a distinction between observing all the modes in a ring
and conditioning the reading on all the scales leading out of that
ring. The following estimate is for the packet pairing itself. It
uses the unconditioned shell comparison (2) of
[the Wilson shell calculation](../Archive/04-Wilson-RG/YM4_Wilson_Shell_Decay.md#two-local-comparisons)
and the single-path count of `q-paths`. It makes no use of the
proposed angular Hessian estimates or the masked version of `est-R`.

Work first on the unselected microscopic sequence of `lem-centre-record`.
Fix a bounded packet $F$ at positive time clearance, $\|F\|_\infty\le1$.
For each of the $M\le Cg^{-2}$ disclosures write $A_j$ for the added
record and $\mathcal D_j$ for all the earlier data, including the
two sides. Take $n$ concentric intervals about its position from
$r_0=k^C g$ up to $a_k^\alpha$ with ratio $b=k^\delta$ as in
`lem-tube`. The fixed $C$ can contain the entire polynomial window
of the angular calculation inside the first ball. Use the microscopic
shell assignment there. In particular $F$ is exterior to the last
shell for large $k$. Write $\mathcal D_{j,S}$ for the end data and
the data of $\mathcal D_j$ on the intervals in $S\subset[1,n]$,
omitting the other interval lists. For these data let
$$
   P_{j,S}Y=\mathbb E[Y\mid\mathcal D_{j,S},A_j]
                         -\mathbb E[Y\mid\mathcal D_{j,S}] .
$$
This is an orthogonal projection. For any fixed $\theta<3/4$,
choosing $\alpha>0$ sufficiently small, there is $\epsilon>0$ with
$$
 \sum_{j=1}^M\ \sum_{|S|\le\theta n}
            \|P_{j,S}F\|_2^2\ \le\ C g^\epsilon .                 \tag{FP}
$$
In each term one can even use the entire inner raw region in
place of $A_j$. The two end lists used in conditioning must stay
on their respective sides of the selected intervals. One can
choose other deterministic interior records, including functions
of the observed bank frames, by this same enlargement. For auxiliary
draws include their raw stencils and independent seeds on the same
side of the chosen cut. No cell-by-cell approximation of a limiting
renormalised insertion is used.

*Proof.* Use the two paths of `lem-chain` with observations
$\mathcal D_{j,S}$. For $i\notin S$ the interval has no internal
observations. Its ratio is that of the two ordinary raw walls
against their product. For any $\lambda<4$ sufficiently close
to four the bound $|w_i-1|\le b^{-\lambda}$ fails with probability
at most $k^{-q}$ for any prescribed $q$ under both laws. Indeed
apply (2) with a strictly larger exponent and convert the two
excess tails. Use the same shell thickness convention as for (2);
neighbouring assigned readings can use the incident shell.
For $i\in S$ use just $|\sigma_i|\le1$, with no likelihood
estimate or sparsity assumption on its observations.

In the proof of `lem-count` count failures only among $i\notin S$.
The original single-path bad events there depend just on the two
walls. The two copies conditional on the retained observations
still have the original marginals on averaging. In the crossed
terms reset only the specified empty intervals. The other likelihood
factors are unaltered in both paths, and exchanging complete
segments between the resets preserves all the retained observations.
Thus the simultaneous failure bound is $k^{-q|J|}$ for
$J\subset S^c$, uniformly in the choice of $S$, with the initial
probability power increased as in `lem-count`. With
$\lambda'<\lambda$ this gives
$$
 \|P_{j,S}F\|_2^2\le
       4(C b^{-2\lambda}+C k^{-q})^{n-|S|}
       \le C b^{-2\lambda'(n-|S|)} .
$$
For the first inequality use the exterior-to-interior direction
of `lem-chain` and project from the full inner record. The number
of choices of $S$ is at most $2^n=g^{-o(1)}$, since
$n=O(k/\log k)$. Hence the sum is at most
$g^{2\lambda'(1-\theta)(1-\alpha)-2-o(1)}$. Choose $\lambda'<4$
and $\alpha$ so that the exponent has strict positive margin.
The bound uses the uniform index range of `q-paths` at fixed
period. The cutoff can be taken to infinity first for fixed $k$,
since each comparison is uniform there and the list is finite.
The same argument permits a fixed finite positive-clearance
packet approximation with a fixed bound in place of one.

*Optimisation over the observations.* For an arbitrary array of
square-integrable readings $B_{j,S}$ of $(A_j,\mathcal D_{j,S})$,
centred given $\mathcal D_{j,S}$, supported on these subsets,
$$
 \left|\mathbb E\overline F\sum_{j,S} B_{j,S}\right|
       \le C g^{\epsilon/2}\left(\sum_{j,S}\|B_{j,S}\|_2^2\right)^{1/2}.
$$
This is projection and Cauchy-Schwarz in the direct sum. The norm
of this pairing on the direct sum is exactly the square root of
the left side of (FP). In particular the weights selecting an
angular direction can themselves be unrestricted functions of
the available data. The estimate already includes the supremum
over such choices, with no cost for the number of angular modes.
It also allows choosing which intervals to inspect successively
from the end data and the earlier inspected observations, provided
the choice is made before observing $A_j$. Indeed the event of
ending with set $S$ is measurable on $\mathcal D_{j,S}$, so the
centred reading can be restricted to that event.

*What is left for the true packet.* Put $d_j=P_{j,[1,n]}F$.
It has $\mathbb E[d_j\mid\mathcal D_j]=0$ and
$\sum_j\|d_j\|_2^2\le1$. Write
$B_{j,S}=\mathbb E[d_j\mid A_j,\mathcal D_{j,S}]$.
Then $B_{j,S}$ is centred given $\mathcal D_{j,S}$, and
$\sum_{j,|S|\le\theta n}\|B_{j,S}\|_2^2\le 2^n$. Define
$$
      b_{j,S}=\sum_{U\subseteq S}(-1)^{|S|-|U|}B_{j,U}
$$
with the sum including $S$ itself. The exact finite inclusion-exclusion
identity gives $d_j=\sum_S b_{j,S}$. In the sum over $|S|\le\theta n$
the coefficient of any one $B_{j,U}$ has modulus at most $2^n$.
The displayed pairing bound therefore implies
$$
 \sum_j\|d_j\|_2^2=
       \sum_j\sum_{|S|>\theta n}\mathbb E[\overline F b_{j,S}]
                   +O(g^{\epsilon/2-o(1)}) .                      \tag{FP2}
$$
This is a signed decomposition of the **true prediction gain**.
It does not assert orthogonality of the $b_{j,S}$ or a norm
approximation of $d_j$ by a sum of its short projections. For
a reading $Y$ measurable on $(A_j,\mathcal D_{j,S})$, replacing
its centring by the full one adds exactly
$\mathbb E[Y\mid\mathcal D_{j,S}]-\mathbb E[Y\mid\mathcal D_j]$.
This difference is a function of the banks and earlier disclosures
and can involve every omitted interval. The estimate gives no
bound on its pairing with $F$ by itself. In particular (FP)
does not exclude a large response selected by the full conditioning
or prove (H1'').

<a id="lem-fixed-sides"></a>**Full side centring for a fixed packet.**
There is a further conclusion when the directions are selected
from a common exterior and from individual neighbourhoods of the
sphere. Unlike (FP), this one uses that the packet stays fixed.
Use the nested **time-zero** sides $S_s$ of the notation section
and their projections $P_s$ on the common ordered-limit probability
space. Put $d_k=4a_k^\alpha$, decreasing $\alpha$ if needed.
Use $M\le Cg^{-2}$ centres on the sphere. Let $Y_j$ be any
reading of the full raw neighbourhood of radius $r_0=k^Cg$ at
centre $j$ together with $S_{d_k}$. The radius can be enlarged
by a fixed polynomial factor. For $Y=\sum_j Y_j$ one has
$$
 \big|\langle F,(1-P_g)Y\rangle\big|
 \le C_F g^{\epsilon/2}\Big(\sum_j\|Y_j\|_2^2\Big)^{1/2}
      +\|(P_g-P_{d_k})F\|_2\,\|(1-P_{d_k})Y\|_2 .                 \tag{FP3}
$$
The last projection difference tends to zero. In particular the
pairing vanishes if the sum of the individual squared norms is
$g^{-o(1)}$ or bounded and the centred aggregate has bounded norm
at $d_k$. One may replace $F$ by its prediction $f$ from $X_0$
when the readings are on the row. This includes a single
normalised detector with no bound at all on how many angular
coordinates enter that detector.

Indeed first pair against $(1-P_{d_k})Y$. All the conditioning
used here is exterior to the last shell. Use the empty-subset
case of the proof of (FP) for each raw ball with just this exterior
list. Sum by Cauchy-Schwarz. For the difference use
$(P_g-P_{d_k})P_{d_k}=0$ **once on the sum**. On the space of
`lem-ergodic` both projections applied to the fixed packet
converge in second norm to its projection on
$\bigvee_{s>0}\mathfrak S_s$ by monotone convergence of projections.
This does not use the equality of that field with the whole row.
Equivalently one can choose a common subsequence realising the
ordered limits of the countably many squared projection norms
first, keep $g,d_k$ fixed when taking each limit, and then let $k$
grow. For the first term the finite-cutoff projection bounds
pass to that space by the variational characterisation of the
second norm, first for bounded tables and then by completion.
A bounded compact packet is used here with its positive-clearance
representatives on the original sequence. There is no estimate
uniform in a packet that changes with $k$ in the second term.

For one ball this even gives
$$
 \sup_{\|Y\|_2\le1,\ Y\in L^2(S_{d_k},\,\mathrm{ball})}
       |\langle F-P_g F,Y\rangle|=o(1)
$$
uniformly over the centres. The supremum is taken **after** using
the full side prediction $P_g F$. What is restricted is the
information available to the reading. A coefficient can use all
the modes and fields inside its own ball and all common distant
side data. It cannot in general use the rest of $S_g$ in between.
Also (FP3) controls the norm before subtracting the fine side
prediction, not a normalisation solely in the quotient by
$L^2(S_g)$. A nearly side-measurable reading can have a much
smaller norm in that quotient.

*A single omitted interval suffices for a single detector.* Fix
any centre and one of the intervening intervals. Write $\mathcal C$
for all of $S_g$ except its readings in that interval, keeping
$S_{d_k}\subset\mathcal C$. Let $\mathcal L$ consist of
$\mathcal C$ and the full inner raw ball. Remove a margin at the
two walls if needed for the stencils. Then, uniformly in the
centre and interval, for every $\lambda<4$ sufficiently close
to four,
$$
 \|P_{\mathcal L}(F-P_gF)\|_2
       \le C_F b^{-\lambda}+\|(P_g-P_{d_k})F\|_2=o(1).             \tag{FP4}
$$
For the first term use `lem-chain` on that **one** empty
interval, with the inner data and all the remaining outer side
data at the ends. Its good ratio follows from (2), and the
four exceptional ratios cost an arbitrarily high inverse
power by the single-position argument of `lem-count`.
Thus $\|(P_{\mathcal L}-P_{\mathcal C})F\|_2\le C_F b^{-\lambda}$.
Subtract $P_{\mathcal L}(P_g-P_{\mathcal C})F$ and use the
nesting of the three side fields. No union over the positions
is needed for this supremum of deterministic norms.

Consequently if $\|Y_k\|_2\le1$ is computed from a single such
ball and all sides, and
$|\langle F-P_g F,Y_k\rangle|\ge c>0$ along a sequence, then
for **each** of the $n$ intervals its mean squared error on
removing that interval obeys
$$
      \|Y_k-P_{\mathcal L}Y_k\|_2^2
                  \ge (c-o(1))^2/\|F\|_2^2 .
$$
This follows by applying (FP4) to the projected term and
Cauchy-Schwarz to the residual. In particular the sum of
these squared sensitivities grows at least linearly in $n$.
The sensitivities need not be orthogonal. This explains why
the single-detector conclusion cannot simply be summed to
prove absence of a signal from all columns together.

<a id="lem-central-packet"></a>**What one omission does to a central vacuum column.**
Use the row isometry $j$ and a central projection $p\in M_R\cap M_R'$.
Set $q=1-p$ and $f=jp\Omega$. In this argument the side fields
$\mathcal S_g$ use a compact spatial enclosure, fixed or increasing
as $g\downarrow0$, with union generating $\mathcal S$. Write $P_g$
for their conditional expectations. Work in a common representation
with the ordered row and packet comparison of `lem-field`, the
joint raw reading replacement of `q-loops` and the empty-interval
estimate used in (FP4). A transfer of the latter to an individual
phase must be justified in that representation. An averaged bound
for the periodic law is not by itself a bound uniform in a prescribed
phase.

*Centrality before removing an interval.* For physical vectors $u,v$
put $H_{u,v}=\overline{jpu}\,jqv$. We use
$$
                  \mathbb E[H_{u,v}\mid\mathcal S]=0 .               \tag{CP1}
$$
For physical side multipliers this is the orthogonality in
[the centre exchange](../Archive/06-Spatial-reconstruction/YM4_Centre_Exchange.md).
For the indicated raw side fields the compression argument is as
follows. Take a bounded raw table $D$ at fixed positive clearance
in a fixed box. Its compression is $j^*M_Dj$, where $M_D$ acts
on the probability space. In the two-region replacement in
`lem-germ` use the pairing with
$\overline{\tau_t ju}\,\tau_t jv$ on the one displaced row
instead of a squared loss. First truncate both row functions
at a fixed bound. Both replacements preserve the pairing up
to the variation errors times that bound squared and $\|D\|_\infty$.
Untruncate by Cauchy-Schwarz, uniformly in the table approximations;
then $t\downarrow0$ by row continuity. Thus the operators of the
replacing histories converge weakly to the compression. To see
this with the two different time displacements at the ends of
a history use translation continuity again and the uniform table
bound. This is the single-time use of the
[joint raw reading argument](../Archive/02-Reconstruction/YM4_Measured_RG.md#joint-observations-of-the-raw-rows).

Each history commutes asymptotically with $p$ in weak matrix
elements by the insertion proof of `lem-comm` with fixed spare
clearance. This part uses only the bounded table and shrinking
duration, then the weak limit. It uses $p\in M_R'$ for the
inside readings and $p\in M_R$ for the outside readings.
Consequently $p(j^*M_Dj)q=0$. Increase the boxes and decrease
the clearances using convergence of conditional expectations
in first norm. This proves (CP1) without identifying the raw
table itself with a physical multiplier.

*Gauge invariance.* Predictions of gauge-invariant cleared packets
from raw link lists closed under site gauge changes are gauge
invariant as functions of those lists. Indeed conditional expectation
intertwines the action since the measure is invariant and the
observation field is invariant as a sigma field. At finite cutoff
take the site Haar average for a pointwise invariant version.
Use the row isometry and second-norm approximation for $f$,
and first-norm approximation for $H_{u,v}$. This gives invariant
representatives by approximation on the Wilson sequence. There
is no projection $p$ imposed in a finite-volume integral. In
particular, a bare open transporter is not a scalar candidate.

*One omitted interval.* Let $\mathcal L_i$ be the field in (FP4)
for position $i$ in the list of rings, with the same time-zero
sides and with the small ball restricted to the zero row. For
any fixed $Y\in L^1(\mathcal M_0)$,
$$
  \sup_i\|\mathbb E[Y\mid\mathcal L_i]
                  -\mathbb E[Y\mid\mathcal S]\|_1\longrightarrow0 . \tag{CP2}
$$
For $Y$ in second norm the conclusion holds in second norm as
well. Indeed for a packet prediction $Y=\mathbb E[F\mid X_0]$
the inner and outer data are on the row, so the tower property
replaces $F$ by $Y$ in the empty-interval estimate. The other
term is bounded by $\|(P_{\mathcal S}-P_{d_k})Y\|_2$ by nesting
of the retained side lists. Take second-norm approximations by
packet predictions as in `lem-field`, with the accuracy fixed
before $k$ increases. The two contractions cost twice that accuracy
regardless of $i$. For first norm truncate and repeat. This
argument does not demand an energy bound on $p\Omega$.

Apply (CP2) to $H_{u,v}$ and use (CP1). Uniformly in the omitted
interval and all bounded tables of modulus at most one of the
remaining data, the off-diagonal matrix element between $pu$ and
$qv$ tends to zero. For the vacuum specifically,
$$
 m=\mathbb E[f\mid\mathcal S]=\mathbb E[|f|^2\mid\mathcal S],
 \qquad 0\le m\le1,\qquad
 \|f-m\|_2^2=\mathbb E[m(1-m)] .                                  \tag{CP3}
$$
Indeed (CP1) gives $\bar m=\mathbb E[|f|^2\mid\mathcal S]$
and application to $q$ gives the other inequality. Now if a
sequence $Y_k$ converges in second norm to $f$, then
$$
  \sup_i\|(1-P_{\mathcal L_i})Y_k-(f-m)\|_2\longrightarrow0 .       \tag{CP4}
$$
This follows by contraction from (CP2) for $f$. It remains true
after averaging the residuals with any deterministic probability
weights on the omissions. Thus averaging does not gain an
inverse number of rings. If the predictors themselves are
measurable on a single ball and the two sides with even one
interval omitted at each $k$, then $f=m$ and $m$ is an indicator.
For unrestricted predictors (CP4) does not imply $f=m$.

*What telescopes for the predictor.* At finite cutoff let
$\mathcal A_i$ contain all side data and the whole raw interior
through wall $X_i$, with $\mathcal A_i$ increasing outwards.
Let $T_i$ be the side observations carried by the exterior of
this cut, including incident links as needed, so $T_i$ decreases.
For a bounded packet $F$ beyond the last wall put
$$
       U_i=P_{\mathcal A_i}F-P_{T_i}F
           =P_{X_i,T_i}F-P_{T_i}F .
$$
The last equality is the microscopic plaquette Markov property.
The projections $P_{\mathcal A_i}-P_{T_i}$ have nested ranges,
since one field increases and the subtracted field decreases.
Hence exactly
$$
  \sum_{i<n}\|U_{i+1}-U_i\|_2^2=\|U_n\|_2^2-\|U_0\|_2^2 .          \tag{CP5}
$$
The contrasts $U_i$ are invariant for an invariant packet.
For a central column approximable from the innermost ball and
the full sides, first approximate $f$ by cleared packets in
probability second norm as in the translation argument of
`lem-field`. The first projection then approximates $f$ for
**every** larger wall by nesting, and the second approximates
$m$ by the common far sides and (CP3). For this last use
$T_i\subset\mathcal S$ and $T_i\supset\mathcal S_{d_k}$.
Thus such a nonzero residual would have to be reproducible by
each wall and the exterior sides alone. The assertion about
convergence uses contraction, not a sum of approximation
errors over the walls.

*Scope.* Vector convergence to $p\Omega$ and operator convergence
to $p$ are distinct. A strong limit of physical multiplication
operators is already a multiplication operator, by strong closure.
Assuming that convergence in order to prove membership in the
multiplier algebra would be circular. Also, recovering one
central column is weaker than cyclicity in (H1). The single-ball
argument has not restricted the full collective predictor
to such an observation field.

<a id="lem-predictor-swap"></a>**The packet's own contrasts on the nested Wilson walls.**
The sum of squared differences in (CP5) gives no lower bound
on dissipation. In fact, if the single-ball predictor in that
paragraph converges, both end predictions after subtraction tend
to $f-m$, so their difference of squared norms goes to zero.
One can instead follow how *distinguishable* two possible values
of the predictor are on the outside of the walls. The following
calculation keeps the dependence on the column, and has a
collective version with no single-ball assumption.

Work with the representation inputs of `lem-central-packet`.
For this calculation use spatial time-zero links, beginning with
the two sides $\mathcal S_g$ and adding groups $A_j$ of the missing
row links in deterministic order. Use a compact enclosure increasing
to the one used for the row, and $\mathcal D_j$ for the data just
before group $j$. Write $\mathcal Y$ for the final list. For a
column $Y$ in the probability second norm put
$$
   d_jY=P_{\mathcal D_j,A_j}Y-P_{\mathcal D_j}Y,\qquad
   \Delta_j Y=d_jY(A_j)-d_jY(A'_j).
$$
The two draws are independent given $\mathcal D_j$ and the common
argument of the two functions is understood. Use $\mathbb E_j$
for this joint law, including the original data marginal. In
particular
$$
  \frac12\sum_j\mathbb E_j|\Delta_j Y|^2
       =\|(P_{\mathcal Y}-P_g)Y\|_2^2 .                           \tag{PS1}
$$
The same proof works for any increasing lists with the indicated
support and gauge properties. In the collective case of the time-zero
row one can exhaust the row by finite boxes, or take the full
spatial period at finite cutoff. For a growing compact enclosure
used below require $P_{\mathcal Y}Y\to Y$ for the column in question.
The estimates before this last limit need no exhaustion.

For each group put it inside the first wall of its chain as in
`lem-tube`. Use a last wall of radius tending to zero. At finite
cutoff let $\nu_{j,a}$ be the law of the last wall given
$\mathcal D_j,A_j=a$, and put
$$
  t_j=\sup_{0\le h\le1}|(\nu_{j,A_j}-\nu_{j,A'_j})h|,\qquad
  R_j=\prod_i\sigma_{j,i},\qquad
  r_j=\mathbb E_j[R_j\mid\mathcal D_j,A_j,A'_j] .
$$
This convention gives $0\le t_j\le1$. The same bound holds for
the loss in distinguishability after projection to any common
exterior kernel. All three numbers refer to the sampled laws,
without putting a central projection at the cutoff.

*The two orientations.* One has $t_j\le r_j$ almost surely.
Indeed condition on the **ordered** inner pair and the unordered
pairs of wall values. Include the two possible labels of the
first wall relative to the inner pair. Subsequent relative
labels are independent signs with the means, in absolute value,
$\sigma_{j,i}$ of `lem-chain`. To verify this with the ordered
inner pair, write the two path weights as a product of the
paired transition factors. Only the initial factor depends
on the absolute label of the first wall. The last factor after
integrating both exteriors is symmetric in the final pair.
Summing over the first label can only decrease the absolute
mean of the last label. Hence the conditional difference of
the two final values of $h$ is bounded in modulus by $R_j$.
Integrating gives the assertion, also for a table chosen from
the ordered inner pair. Values with zero total weight can be
discarded, and equal members of a pair can be split by a fair
independent label. This is a pointwise conditional bound before
taking a second moment.

If $F$ is a real packet with $0\le F\le1$ exterior to every last
wall, the plaquette Markov property gives
$$
                    |\Delta_j F|\le t_j\le r_j .                  \tag{PS2}
$$
The outside conditional mean of $F$ given its boundary and the
outside part of the fixed observations is the same function for
both draws. For complex $F$ with $|F|\le B$ the first bound is
$2B t_j$. Gauge invariance can be kept here. The conditional
mean of an invariant packet transforms equivariantly with the
observed lists. At fixed data average this exterior table over
the wall site changes preserving those lists. Equivalently the
two final wall laws are invariant under the same group of
site changes supported at that wall and fixing the conditioned
readings, since the moved vertices miss the inner pair. Averaging
the maximising table over this compact group leaves the two
integrals unchanged. For full-link data this statement does not
permit a rotation changing the observed links.

*Charging the approximation once.* For $0\le Y\le1$ a fixed
physical row function, approximate it in probability second norm
by a bounded positive-clearance packet $0\le F\le1$ to accuracy
$\epsilon$, using the translation argument of `lem-field` and
clipping. In particular this use requires approximation in the
probability norm, not just convergence after prediction. For
large $k$ all final walls avoid that packet. From (PS1)--(PS2),
$$
 \frac12\sum_j\mathbb E_j (|\Delta_j Y|-t_j)_+^2
       \le \frac12\sum_j\mathbb E_j|\Delta_j(Y-F)|^2
       \le \|Y-F\|_2^2 .                                         \tag{PS3}
$$
First take the ordered upper limit for a fixed $k$ and packet,
then $k\to\infty$ and $\epsilon\downarrow0$. This gives zero
on the left in that order. The same holds with $r_j$.
At finite cutoff use common representatives and the complete
microscopic conditional expectations. The equalities of second
norms of conditional predictions with the corresponding
projections on the ordered space follow by the bounded
variational formula, since the fields allow all bounded families
of tables. One can keep $t_j,r_j$ in the finite-cutoff inequalities
throughout, without interchanging a supremum over wall tables
with a limit of their laws. If working with an exterior positive
selector, put its weight in the last end kernel before disintegrating;
it cancels from the relative signs. Its support must lie beyond
the final walls, as in the positive preparation of
[the fixed-vector construction](../Archive/04-Wilson-RG/YM4_Fixed_Vector_RG.md).

For the central column $f=jp\Omega$ itself no pointwise bound
by one has been used. Instead the same proof with a complex
packet of finite bound $B_\epsilon$ gives
$$
  \limsup_k\frac12\sum_j\mathbb E_j
    (|\Delta_j f|-2B_\epsilon t_j)_+^2\le\epsilon^2 .               \tag{PS4}
$$
For an exhaustive list the left side of (PS1) for $f$ tends
to $\mathbb E[m(1-m)]$ by (CP3). This locates the estimate
on the contrasts of the central column itself. For instance
on $\{t_j\le|\Delta_j f|/(4B_\epsilon)\}$ their total squared
mass with the factor $1/2$ is at most $4\epsilon^2$ in upper
limit. This does not follow from a pointwise bound with an
additive approximation error per column.

*If one shrinking ball carries the residual.* There is a stronger
consequence in the single-ball case. Suppose $P_{\mathcal S_g,A}f
\to f$ for one such ball $A=A(k)$ and $f\ne m$. Some real or
imaginary threshold of $f$ is an event $Y$ not measurable on
$\mathcal S$, with no atom at the threshold. It is gauge
invariant, and $P_{\mathcal S_g,A}Y\to Y$ by thresholding the
predictors at a continuity point. This uses a function of the
row representative, without asserting that $Y$ is a central
operator. Its conditional variance tends in mean to
$v=\|Y-P_{\mathcal S}Y\|^2>0$. In two copies given $\mathcal S_g$
the disagreement event $D=\{Y_1\ne Y_2\}$ has probability tending
to $2v$. On $D$, $|\Delta Y|\to1$ in mean, since the two
predictions converge in second norm. For conditioning on the
ordered inner pair replace $D$ by
$D'=\{|\Delta Y|>1/2\}$; their symmetric difference has vanishing
probability. By (PS3) we obtain
$$
  \mathbb E[1_{D'}(1-t)]\to0,\qquad
  \mathbb E[1_{D'}(1-R)]\to0 .                                    \tag{PS5}
$$
In particular the last-wall laws must be asymptotically mutually
singular on such disagreements in the sense of the first limit.
The second follows since $t\le r$ and $D'$ is measurable on the
inner pair and data. For $n$ intervals and any fixed $0<\eta<1$,
on $D'$ all but $o(n)$ positions in probability must have
$$
   \frac{\min(A_i,B_i)}{\max(A_i,B_i)}\le n^{-1+\eta} .            \tag{PS6}
$$
Indeed $1-\sigma_i\ge\min(A_i,B_i)/\max(A_i,B_i)$ and
$R\le\exp(-\sum_i(1-\sigma_i))$. Even one position with
$1-\sigma_i$ bounded away from zero on a nonvanishing fraction
of disagreements contradicts (PS5). This conclusion uses no
prescribed rate of convergence of $P_{\mathcal S_g,A}f$.

For the collective predictor (PS4) does not imply (PS5).
For example contrast magnitudes on the scale $g$ can contribute
order one to (PS1) over $O(g^{-2})$ groups. The bound on
$t_j$ forced by (PS4) on those contrasts also has scale $g$,
not order one. This is a distinction between the two applications
of the same finite Wilson integral, independent of the choice of
a spatial basis for rotations.

<a id="lem-whole-swap"></a>**The entire sphere, with the central column as weight.**
The distinction at the end of `lem-predictor-swap` can be resolved for
a particular question. There is no need to assume approximation from
one small ball to get a necessary singularity statement. Use the
boundary of a neighbourhood of the **whole sphere**. The separator
is now large and its likelihood must be interpreted accordingly.

Keep the representation assumptions of `lem-central-packet`.
Let $D=\mathcal S_g$ be the fixed side list and $A$ all the
remaining time-zero links in the enclosure. Increase the enclosures
to exhaust the representative in second norm. Write
$Y_g=P_{A,D}f$ with $f=jp\Omega$. Equivalently use bounded row
approximants with error tending to zero in second norm. One can
take gauge-invariant representatives as in (CP1)--(CP3). No
claim is made that $Y_g$ is a central operator at finite cutoff.

Use the distance in space-time from $\{0\}\times\partial B_R$.
Put the first wall at distance $r_0>2g$, the last at $r_n\to0$,
and take any finite list of intermediate distances at fixed $g$.
Use microscopic layers of links with incident margin to separate
successive regions. For instance one can order the elementary
four-cubes by the distance of their centres and use the boundary
subcomplexes together with one further mesh of margin. For a
sufficiently fine cutoff no plaquette meets two nonadjacent free
regions. Each item of $D$ is assigned once to an intervening or
end region with incident walls. The inner end contains $A$.
The topology of the wall is immaterial to this factorisation since
the complete link variables on it are kept. No tree choice on a
noncontractible wall is needed.

Use two independent samples given $D$, denoting expectation in
this pair by $\mathbb E^{(2)}$. Write $\Delta Y=Y_1-Y_2$.
The joint weight of the two possible orientations on interval
$i$ is given by $A_i,B_i$ of `lem-chain`. Equivalently compute
them from the positive Wilson integrals for that interval with
its incident walls and its assigned observations, in the two
pairings. Common endpoint factors cancel. Coordinates of $D$
lying on the walls are fixed in both copies. Write
$$
       \sigma_i=|A_i-B_i|/(A_i+B_i),\qquad R_*=\prod_{i<n}\sigma_i .
$$
All quantities are on the original finite system. For $Y$ a
function of $A,D$ and $F$ exterior to the last wall we have
$$
 \frac12\mathbb E^{(2)}
       \left[|\Delta Y|^2(1-R_*^2)\right]
 \ \le\ \frac12\mathbb E^{(2)}|\Delta Y-\Delta F|^2
 \ \le\ \|Y-F\|_2^2 .                                             \tag{WS1}
$$
In particular this compares two **specific** columns without
a supremum over endpoint tables.

To prove the first inequality, fix the ordered exterior pair,
the unordered wall pairs, the unordered inner pair and the common
observations. The relative labels on consecutive walls are
independent signs with absolute means $\sigma_i$. The end factors
may each supply another sign of absolute mean at most one.
Indeed specifying relative labels together with the fixed last
label determines all the others and the conditional density
is a product of the paired factors along the chain, also with
these end factors included. Thus the conditional mean of
$\Delta Y$ has modulus at most $R_*|\Delta Y|$. Its squared
modulus before averaging is fixed. The conditional variance is
therefore at least $(1-R_*^2)|\Delta Y|^2$, and $\Delta F$ is
already known. The second inequality is the independent-copy
identity for $Y-F$ given $D$. The proof works for complex
amplitudes. It also works for a positive selector supported
in the exterior, by including its factor in that end.

By (CP3) and exhaustion,
$$
      \tfrac12\mathbb E^{(2)}|\Delta Y_g|^2
        =\|P_{A,D}f-P_g f\|_2^2
           \ \longrightarrow\ v=\mathbb E[m(1-m)].                \tag{WS2}
$$
To use (WS1), fix a bounded positive-clearance packet approximating
$f$ in probability second norm as in `lem-field`. For sufficiently
small $g$ it is exterior to **all** the walls. Take the ordered
upper limit first, using the finite-lattice representatives, then
$g\downarrow0$, then the approximation error to zero. Thus the
left hand side of (WS1) tends to zero. This argument charges no
factor for the number of columns, the wall area or the rank of
an angular space. It is equally valid for a single interval
from $r_0$ to $r_n$ and for a list with length tending to infinity
as $g\downarrow0$. There is no exchange of limits of conditional
densities at specified link values.

*What this forces on the original paired integral.* If $v>0$,
weight the pair law by $|\Delta Y_g|^2/\mathbb E^{(2)}|\Delta Y_g|^2$
and write $\mathbb P_*$ for this probability. In the same order
of limits,
$$
   \mathbb E_*(1-R_*^2)\longrightarrow0,\qquad
   \sum_{i<n}\frac{B_i}{A_i}\longrightarrow0
                         \quad\text{in }\mathbb P_*\text{-probability}. \tag{WS3}
$$
Here $A_i$ is the **realised** pairing and $B_i$ the pairing
obtained by exchanging the continuations. For the second assertion
condition on the unordered pairs including both ends. The weight
is fixed on them. The probability of a less likely relative
label at position $i$ is $(1-\sigma_i)/2$, counting ties at
probability one half by a fixed convention. Since
$\sum_i(1-\sigma_i)\le-\log R_*$, that sum tends to zero in
probability. The probability of any less likely label tends
to zero by the conditional union bound capped at one. On the
remaining event $B_i/A_i=(1-\sigma_i)/(1+\sigma_i)$. This
proves (WS3), including the ordered sign.

There is a useful precaution about the size of this effect.
For an individual interval put $L_i=B_i/A_i$. Swapping the two
continuations is an involution preserving the conditioning data,
the weight and all paired factors except the one at the join.
The Radon-Nikodym derivative of the swapped pair is $L_i$.
At each finite cutoff, on the common positive support,
$$
  \mathbb E_* L_i=1,\qquad
  \mathbb E_*\sqrt{L_i}=\mathbb E_*\sqrt{1-\sigma_i^2}
            \le \sqrt{\mathbb E_*(1-R_*^2)} .                      \tag{WS4}
$$
The second identity follows by averaging the two possible
relative labels. Thus the first moment of the swap likelihood
cannot be used as a positive lower bound for the overlap. Its
square-root moment must go to zero uniformly in the choice of
the interval if $v>0$.

*Which singularity matters.* The weight in (WS3) is uniformly
integrable in the ordered limit since $Y_g\to f$ in second norm
and each copy has its original marginal. In particular a positive
fraction of the unweighted pairs would have to exhibit this
behaviour. The conclusion concerns the full conditioned
orientations. It says nothing by itself about which modes make
the two pairings distinguishable. The whole walls contain many
high-frequency variables. Their square-root overlap could be
small even if none of those variables transmits the fixed
column. A useful refinement is to keep only the predictor at
one end, as follows.

*A single bit at every wall with the inner side data removed.*
For $v>0$ take a continuity threshold of the real or imaginary part
of $f$ as above, giving $Z\in\{0,1\}$ and
$$
       v_Z=\mathbb E\operatorname{Var}(Z\mid\mathcal S)>0 .
$$
It suffices to take one threshold from a countable generating
set avoiding atoms: if all the events were side measurable, then
$f$ would be as well. The event is a gauge-invariant function
of the vacuum column in the row representation. It is not
asserted to represent a projection in the local centre.

Let $Z_g=P_{A,D}Z$ and let $F$ be a $[0,1]$-valued cleared
approximation to $Z$ exterior to the last wall. For every $i$
let $\mathcal I_i$ contain the full interior through wall $X_i$
and **all** of $D$. Write $D_i^+$ for just the exterior part
of $D$, allowing incident observations. By microscopic Markov
factorisation,
$$
      M_i=P_{\mathcal I_i}F=P_{X_i,D_i^+}F .
$$
No spatial links of $D$ strictly inside wall $i$ are inputs to
the last function. Importantly the column continued from the
outside is $F$, not $Z_g$ which can explicitly depend on the
side observations. The martingale $M_i-Z_g=P_{\mathcal I_i}(F-Z_g)$
has maximal second norm at most $2\|F-Z_g\|_2$. Thus
$$
     \|\max_{0\le i\le n}|M_i-Z|\|_2
               \le 2\|F-Z_g\|_2+\|Z_g-Z\|_2 .                     \tag{WS5}
$$
Use the same limits as in (WS1); one can take a slow diagonal
of packet accuracies. For each fixed accuracy the last wall
eventually misses the packet. No density comparison has to
be uniform in the complexity of this diagonal. All conditional
means at finite cutoff can be chosen gauge invariant. The binary
readings $B_i=1_{\{M_i>1/2\}}$ agree with $Z$ at **every** wall
simultaneously off a set of probability tending to zero, by
(WS5). Also $P_D Z\to P_{\mathcal S}Z$ in the second norm.

Here is a quantitative consequence for the two endpoints of
an interval. Compare their joint law given $D$ with its conditional
product, using only the respective scalar readings. For any
$0\le i<j\le n$ use the event $B_i\ne B_j$. Its joint probability
tends to zero; its conditional product probability, integrated
in $D$, tends to $2v_Z$, uniformly in the pair. Indeed the latter is
the mean of $a_i+a_j-2a_i a_j$ with $a_i=P_D B_i$ and
$\sup_i\|a_i-P_D Z\|_1\le\mathbb P(\exists i:B_i\ne Z)$.
This also holds on conditioning just on $D_i^+$: both tables
remain functions of their respective walls and this common record.
For the latter assertion the conditional means of $Z$ given
$D_i^+$ converge uniformly to $P_{\mathcal S}Z$ by nesting
between the common distant sides and $\mathcal S$.
So a discrepancy of fixed size would already be present on
a *binary* comparison, even after dropping the entire inner
part of the side conditioning. This is different from finding
a large total variation distance for all the wall coordinates.

There is also an additive loss for the very same scalar. Put
$L_i=P_{X_i,D_i^+} B_n$. Then $L_i=P_{\mathcal I_i} B_n$
by the same factorisation, and $L_n=B_n$. With
$\mathfrak h(a)=-a\log a-(1-a)\log(1-a)$ and the endpoint values
zero,
$$
 \sum_{i<n}\mathbb E\,
  {\rm KL}\big({\rm Bern}(L_{i+1})\,\|\,{\rm Bern}(L_i)\big)
 =\mathbb E\,\mathfrak h(L_0)
 \le \mathfrak h\big(\mathbb P(B_n\ne B_0)\big)=o(1).             \tag{WS6}
$$
Expand the logarithms and use $\mathbb E[L_{i+1}\mid\mathcal I_i]=L_i$,
first truncating any endpoint logs. The inequality follows by
conditioning the error bit $1_{\{B_n\ne B_0\}}$ on $\mathcal I_0$,
then applying Jensen. Yet $\operatorname{Var}(B_n\mid D)$ has
mean tending to $v_Z>0$. This simultaneous statement does not
apply to a freely chosen array of directions at successive
scales. It follows for the one event selected from $p\Omega$.

Neither the existence of a nonzero $v$ nor the impossibility of
this transmission has been established here. In particular the
empty-interval estimate for a ball in (FP4) cannot be applied to
these tubular walls enclosing the entire sphere. Their diameter
does not shrink with their normal thickness.

<a id="lem-middle-fill"></a>**Propagation to larger rings with an unchanged microscopic time layer.**
There is a way to separate the recursion at large radii from the
problem of changing the thickness of a held layer. It uses the
microscopic records of `lem-centre-record`. In this argument no
transition from a conditional Hessian on a square to an inverse on a
larger square is used. The two inputs below remain to be established.

Use the original Wilson law on a period, with no phase selection.
Take the fixed thin layer $D$ of `lem-centre-record` of time
half-width $H\ll g$. Allocate each coordinate of $C(D)$ once, by
a site of its link or plaquette. Take a deterministic tiling of the
prescribed spatial sphere by patches of diameter at most $Cg$ with
at most $C(1+t/g)^2$ patches meeting any ball of radius $t$.
For example use nearest cells of a maximal $g$-separated set.
Allocate the coordinates in the missing tube to these columns by
nearest projection. Include a fixed spare spatial margin at the tube
faces if necessary. Each column lies in a ball of radius $C'g$ about
its centre. The set of columns already observed is called the mask.
All other coordinates of the layer outside the tube are observed.
The same convention applies to the original martingale in the columns.

Take $b=k^\delta$ and $r_j=b^j r_*$ for $j\ge0$, $r_*\gg g$,
up to the last ring used in `lem-tube`. Use microscopic shells with
a fixed number of microscopic spacings of margin for the plaquettes.
Use the same assignment by position for the observed coordinates
of each interval, splitting a column at a shell if necessary. In the
following one may use the inner and outer raw regions, through the
incident shells, as the two endpoints: for the interval observations
the ratio for the regions is the ratio for the shells by the plaquette
factorisation. No assertion of independence for reached shells enters.

Fix $1<\kappa<\kappa_f$, put $\lambda=b^{-\kappa}$, and take
$h=256$. Choose a fixed integer $d>h+4$ so large that
$$
                \kappa(d-2-h+1)>d+1+\kappa .                      \tag{MF1}
$$
The two input ranges for the induction are as follows.

1. For $0\le j<d$, use the masked one-interval comparison of
   `est-R` with tolerance $\lambda$. It is sufficient to have it
   for the masks reached by the recursion below, uniformly in the
   deterministic choice of mask.
2. For $j\ge d$, use the **completely filled** comparison on the
   annulus $[4r_j,br_j/4]$ with the same microscopic thickness $H$,
   at tolerance $O(b^{-\kappa_f})$. This comparison has no missing
   columns and no previously added layer in time.

Allow negligible failure under both laws in both inputs. Use (2) in
the range of (AR). Then `est-R` with tolerance $\lambda$ holds on
the whole list, uniformly for the starting masks. In particular
these two ranges suffice for the large-radius part of `lem-count`.
Uniformity here means a bound for each deterministic mask, not a
single good set for all masks.

*The middle of an interval.* Let $r=r_j$, $j\ge d$, and let
$I,E,T$ be the inner endpoint, outer endpoint and masked interval
observations. Retain the original observations $T$ **throughout**
the following revelations. Complete just the columns whose centres
are at distances between $3r$ and $br/3$ from the ring centre.
Call the additional microscopic record $R$. This fills the layer
completely in $[4r,br/4]$. It costs no extra time levels, and every
column changed is wholly inside the parent interval. Use any fixed
ordering of the groups below. The mask at a recursive call is
obtained by taking the old mask union the columns in the earlier
groups. A fixed rule from the geometry, independent of link values,
suffices at every call.

Given $T,R$, the filled comparison and `lem-thick` (moving the
artificial cuts) give
$$
              {\cal E}_{\lambda/32}(I,E\mid T,R)=O_q(k^{-q}) .      \tag{MF2}
$$
Indeed first use the complete middle interval only. The remaining
observations of $T,R$ belong to the two end regions with their
incident shells. Attach them to their respective endpoints before
using the clipping argument, then condition on them. A constant
loss in tolerance is absorbed by $\kappa_f>\kappa$. The order here
matters. The two end portions of $T$ have not been discarded in the
calculation of the cost of $R$.

*That cost.* Put $u=b^{-d}r\ge r_*$. Group the missing columns in
the indicated middle region by a separated covering on the sphere
of radius $u$ with centres there. This gives at most $Cb^{2(d+1)}$
groups of diameter $O(u)$. For each nonempty group $Q$ take a centre
of one of its columns. In the comparison of $Q$ with $E$ given $T$
and all preceding groups, take the $d-2$ intervals with inner
radii
$$
                        b u,b^2u,\ldots,b^{d-2}u .
$$
The outermost radius is $r/b$. Every shell and interval used,
including its microscopic stencils, is strictly inside the parent
annulus with spare room. This follows from the two margins
$3r-r$ and $br-br/3$. Thus each of their lists of observations is
**exactly** the restriction of the updated mask, with no trace of
the parent cuts. There is no condition on what the updated mask
looks like inside the middle interval. The two end regions of this
arm can carry all other observations and $E$ as in (AR). This
construction repeats at arbitrary depth. In particular no artificial
cut of an ancestor is inherited as a boundary of the occupied row
in a descendant interval.

Suppose the failure probability at all earlier indices of these
calls is at most $p$ under both one-interval laws. By (AR) with
$m=h$ the excess for each group is at most
$C_d p^4+C_{d,D'} k^{-D'}$ at tolerance
$\epsilon=4(4\lambda)^{d-2-h+1}$. The separated alternates
in (AR) are available since the shell widths are $o(u)$.
By (MF1),
$$
       C b^{2(d+1)}\epsilon^2=o(\lambda^2/(\log k)^2).
$$
Consequently (AS), with a fixed reduction of its threshold, gives
$$
 {\cal E}_{\lambda/32}(R,E\mid T)
       \le C_d b^{2(d+1)}p^4 + C_{d,D'}k^{-D'} .                   \tag{MF3}
$$
In this formula increase the initial accuracy in (AR) by
$2\delta(d+1)$ and a spare power. No union over all masks or over
the branches of the entire recursion was taken.

*Dropping the columns.* First replace the joint law by its clipped
density from (MF2) over $P_{T,R,E}P_{I\mid T,R}$, paying its excess.
Replace the base $P_{T,R,E}$ of this clipped law by the clipped
density of (MF3) over $P_T P_{R\mid T}P_{E\mid T}$, with variation
cost at most $1+\lambda/32$ times that excess. Both density factors
are between $1-\lambda/32$ and $1+\lambda/32$. The marginal after
dropping $R$ is therefore within relative $\lambda/4$ of
$P_T P_{I\mid T}P_{E\mid T}$ apart from the two variation costs.
The ratio tail conversion gives the induction bound
$$
          C_d b^{2(d+1)+\kappa}p^4+C_{d,D'}k^{-D'} .              \tag{MF4}
$$
Given an accuracy $q$, choose $q'>q$ so that
$3q'>\delta(2(d+1)+\kappa)+1$, and use $D'>q'+1$.
Then (MF4) preserves $p=k^{-q'}$ for large $k$. The bound is uniform
in the number of larger intervals. All replacements concern the
original microscopic law before any limits. Equivalently for a
fixed $k$ take ordered upper limits in these finite inequalities
before the induction, since the lists of positions and masks are
finite at that $k$ when positions and columns are fixed in physical
coordinates and rounded at the cutoff.

*Size of the part still requiring an opening.* At a fixed reference
strength $X_k$, if $r_*=g\sqrt{X_k}\,k^\xi$ then the masked
comparisons use radii only up to $g\sqrt{X_k}\,k^{\xi+d\delta}$.
For any fixed positive spare exponent one can take $\xi$ and then
$\delta$ so that this interval, even with a fixed additional power
of $b$ for margins, fits below that spare exponent. In particular
this count does not force a comparison of angular inverses on an
array of diameter $k^{C'}g$ for arbitrary $C'$. Fitting the radii
alone does not supply the masked comparison. Its end records, the
possible filled columns of the mask, and the normalised integral
remain essential. The complete middle comparison in (MF2) is also
a separate Wilson input. The recursion for that comparison can be
studied with no aperture at all.

<a id="lem-two-inputs"></a>**The two inputs of `lem-middle-fill`.** Both are statements of the kind proved in
[the sphere note](YM4_Sphere_Localisation.md). The tags (V..) refer to it. Take
$r_*=k^{C}g$, as in `lem-tube`. The pointwise reverse comparisons, `est-mass` and the angular inverses are not
used.

*Which input is used.* The route uses **input 1 only**, at every radius from $k^Cg$ on, with $V_l$ as known data as in
[`lem-reached-data`](#lem-reached-data). Input 2 is needed only for the recursion in `lem-middle-fill`. It is kept
here as an alternative, for observed microscopic layers.

*Input 2 (filled layer).* The microscopic layer $D$ is observed completely over the annulus. So it separates
the two half spaces there, and by the plaquette factorisation the two sides can be treated one after the
other. On one side this is the decay given the row. The comparison (V25) treats the part above the height
$\tau r$, with the relative error $b^{-2+\rho}$ outside an event of probability $O_q(k^{-q})$. The cells of the
strip below are revealed one after another. By (V27) and (V28) each has an error of at most $b^{-C_2}$, outside
such an event, for any fixed $C_2$. There are at most $b^C$ cells. A variation error $\epsilon$ gives a ratio
that differs from one by more than $b^{-\kappa_f}$ with a probability of at most $2b^{\kappa_f}\epsilon$, under
both laws. Since $b$ is a power of $k$, a large $C_2$ makes this $O(k^{-q_0})$ for the required $q_0$. So input
2 holds for every $\kappa_f<2$.

*Small heights.* The comparison (V25) is used for the whole part of a shell at heights between $\tau r$ and $r$,
with $\tau=b^{-2}$. In [the conditional decay](../Archive/03-Conditional-prediction/YM4_Conditional_Decay.md) the
box has a height comparable with its side, and the constant in (4) there depends on this ratio. So its use needs
a remark. The list of readings is taken in an orthonormal form for the field with zero trace on the known row.
What enters is the sum over the list of the squared tails of the velocities beyond the radius $br$. By duality
it is the square of the Hilbert–Schmidt norm in (V26). This is at most $Cb^{-4}$ for the **whole** half ball, with
a constant that does not depend on the clearance. With
both sides known the row is known up to the distance $g$. The other errors, from the buffer and from the
nonlinear terms, contain powers of $\tau^{-1}=b^2$. They are paid for by the mesh: $D_0$ is a large power of $b$,
and $b$ is a small power of $k$. So the exponent $2-\rho$ is not reduced.

*Input 1 (masks).* The columns already observed are a part of the known data. (2) of
[the conditional decay](../Archive/03-Conditional-prediction/YM4_Conditional_Decay.md) holds for **every**
observation between the two sides and the full data. So it does not depend on the mask, and there is no event
that depends on all masks at once. This gives the part above the height $\tau r$ also near the tube, as all
radii are at least $k^Cg$. Near the row use the proof of (V54), with ordinary cells and $S$-cells. A column that
is observed is known data for the $S$-cells. The induction on the height goes down to $S$-cells of height
$h_1=k^{C_0}g$. There it needs the following statement on **one** scale.

**Convention.** All fields near the row are taken as the records $C(D)$ of [`lem-centre-record`](#lem-centre-record), that is
up to the centre of $G$, with the full plaquettes. See the end of [`lem-local-frame`](#lem-local-frame).

<a id="lem-reached-data"></a>**The known data (`lem-reached-data`).** Use the original setting of `lem-tube`. The
known row is the field $Y=V_l$ of `q-recovery`, outside the tube and in the revealed columns, with
$a_l=k^{-C_5}g$ up to logarithms. An earlier version used the raw links instead. This is not needed, and it causes a
difficulty: then links are fixed at all scales down to the lattice, and the fine fields next to them have to be
treated separately. With $V_l$ the fields finer than $a_l$ are integrated without any condition. I checked what
changes.
1. *The bridge.* In [its proof](../Archive/06-Spatial-reconstruction/YM4_Spatial_Bridge.md) the sides enter only
   through the field $W$ on the two banks, obtained by the spatial reconstruction from finer scales. Start the
   reconstruction at $V_l$ on the banks. Then the initial error is zero, and the recurrence (5) there is the same. So
   the relative rotation of the banks, and the reached row at a coarser mesh $a_i$, are read from $V_l$ and seeds. The
   condition on the indices is $l-i\ge C\log k$, with the gap $g$. It holds for boxes of side at least $k^{C_0}g$.
2. *The conditional decay.* The proof of (1) and (2) in
   [the note](../Archive/03-Conditional-prediction/YM4_Conditional_Decay.md) uses the common data $T$ only to compute
   $M_{\rm obs}$, which is 1. The score of $V_i$ on the varied links is taken given more data, namely the raw layer
   and the history of $V_l$ near the row. This history is at a distance of at least $h_0a_i$ from the varied links.
   It is a part of the outside group in the reverse comparison. I checked this in the archive. The
   [one-step exchange](../Archive/04-Wilson-RG/YM4_Packet_Suppression.md#local-comparison-down-to-the-reached-grid)
   retains the choice seeds, and is applied at each step with the true coarser marginal. The
   [version for histories](../Archive/04-Wilson-RG/YM4_RG_Local_Sums.md#conditional-localisation-of-the-histories)
   keeps the inputs drawn at every finer grid, for any depth. So the field $V_l$ and its seeds may be added to the
   outside group. It only has to keep a distance of $10i^{\eta}$ meshes from the box, with a small $\eta$. Here the
   distance is $h_0=D_0^{1/5}$ meshes, and $D_0$ is a fixed power of $i$. The bound (2) for the score follows as there,
   since its proof treats the whole outside group as one observation.
3. *Both sides of the row.* A reached layer, or a tube with missing columns, does not separate the two half spaces.
   So take the boxes on both sides together, as one list of readings. The velocities with zero trace on the row are
   those of the two sides separately. The whole row gives one common rotation for both. The argument with three
   copies is unchanged.
4. *Small heights.* The induction (V27) ends at the height $b^Ca_l$ above the known row. There the reached field is
   $V_l$ itself, and the known row is a part of it. So no reconstruction is needed.
5. *Separators.* One may take the separating variables to be all fields and choice variables of the forward history in a thickened shell. Work on the fixed comparison cube. At index $j\ge l$ replace the drift centre by the local rule of radius $j^2$. The joint law has the product of (4) of [the reverse calculation](YM4_Local_RG.md#a-comparison-of-conditional-probabilities-in-one-reverse-step) over the steps, times the microscopic Wilson density. Thus a shell containing every crossing stencil separates the end regions exactly in this law. There is no need to condition on an inverse of the chord noise. If the independent chord variables are retained, they are recovered by multiplying the drawn links by the inverse centres. The local replacement of the centres costs $O(e^{-cl^2})$ in joint variation by the chord comparison, summing the one-step errors with $e^{Cj}$ positions at index $j$.

   To compare two such shells, retain all outputs of the [reverse construction (10)–(11)](YM4_Local_RG.md#sampling-with-independent-spatially-located-variables), including the $\alpha$ in (4). At each step use the box order of that construction. Replacing the last conditional first costs the sum of the averaged errors in (5), even when all preceding outputs are kept, since those outputs have their true marginal at the replacement. Restoring the tree gauges and retaining the previously drawn levels are probability kernels of norm one. The same telescoping over the steps therefore gives $Ce^{-cl^{3/2}}$ on the **whole history**. Both constructions retain the reached input $V_l$ when the reverse kernels are compared. If the localisation changes its law, returning to the original joint law costs the forward error just given.

   A shell uses reverse random variables and reached links within $C\sum_{j\ge l}j^{60}a_j\le C'l^{60}a_l$ of it. Consequently two shells with disjoint such enlargements have a product of simulation kernels given $V_l$. This holds for their whole arrays, including adjacent sites in each array. Keeping any observations of $V_l$ costs nothing in the comparison. For a common marginal of the observations the joint variation distance equals the mean conditional distance, and otherwise the latter is at most twice the joint distance by replacing the marginal first. Take $C_5$ large enough that $l^{60}a_l=o(g)$. This proves the restoration used in step 6 of `lem-start` on the comparison cube. The estimate concerns a joint law, not prescribed values of the microscopic shell.
6. *The centre.* For the complete layer $Y$ of `q-recovery` the box times the time interval is simply connected. The joint law with the invariant packet is invariant under centre changes at its vertices. Thus `lem-centre-record` gives $\mathbb E[F\mid Y]=\mathbb E[F\mid C(Y)]$. Use the individual coordinates of $C(Y)$ for the martingale. For a partially revealed layer $D$ these observations need not fix a lift up to site changes. On a simply connected enlarged chart with all plaquettes sufficiently close to one, two lifts of the **same full quotient field** have identical plaquettes, since the centre is finite. Their ratio is flat and hence a site change. This observation alone does not select the periods of the held links when the free quotient field varies. A chart for a mask must respect exactly the revealed coordinates.

<a id="lem-start"></a>**Proposed starting estimate (`lem-start`).** Let $Q$ be an $S$-cell of height $h_1=k^{C_0}g$, with a large $C_0$.
Given the sides, the field at distances of more than $h_1$ from the sphere, and any set of columns, the
dependence of the field in $Q$ on the field in $S$-cells at distances of more than $b\,h_1$ is at most $k^{-q}$ in
variation, outside an event of probability $O_q(k^{-q})$, for every $q$.

*Proof.* The region concerned has a power of $k$ cells of side $g$. Errors may be additive here, of the size
$k^{-q}$. Take two separating shells around $Q$ along $S$, with mutual distance at least $h_1$, inside the available width $bh_1$. The following argument is conditional on the chart, reference and exterior comparisons specified below.
1. *Regular data.* Let $\mathsf A$ be the event that the sides, the known columns and the free field have no
   large irregular cluster in the region, and that $\theta$ lies in the convex set of [`lem-local-frame`](#lem-local-frame).
   The irregular clusters are treated by (V71). The additional probability estimate required for the angles is specified in `lem-local-frame`. Assume this identification for the rest of the coupling.
   By Markov's inequality this holds also given the data, outside an event of the same kind. So both laws to be
   compared may be restricted to $\mathsf A$.
   *The scales.* Let $A,B$ be the enlarged reached regions needed for the two simulations of `lem-reached-data`. Compare the laws given two values $e,e'$ of the reached field on $B$ and the common observations. The microscopic separators are restored only in step 6. Thus the marginal to be integrated is that of $V_l$ with the prescribed observations, without any further conditions on finer links. The layers between $a_l$ and $g(\log X)^{-C}$ have at most $C\log k$ levels and polynomially many cells. Holding centre records must be interpreted as in step 6 of `lem-reached-data`.
2. *The field for given $\theta$.* Let $\bar\theta$ be the smeared average of $\theta$ on cells of side $L_0g$, and $v$ the
   other variables, in the chart of [`lem-one-chart`](#lem-one-chart). For given $\bar\theta$ the action of $v$ is convex
   on a product of balls, with a lower bound $cX(\log X)^{-C}$ and exponentially decaying rows, by (H) there. So by (8)
   of [the local RG note](YM4_Local_RG.md) the dependence over a distance of $n$ cells is at most
   $k^Ce^{-n(\log X)^{-C}}$. Over a power of $k$ cells this is negligible.
3. *The action of $\bar\theta$.* In a known column $\theta$ is held, and the average $\langle\theta\rangle_y$ is taken over
   the held and the free values. The soft average $\bar\theta_y$ itself is **not** fixed there, because it contains an
   independent noise. If all of its cell is known, it integrates out with a constant. Holding $\theta$ restricts the
   minimum in the form of $\bar\theta$ to fewer
   variables and keeps its lower bound. By (V66), with [`lem-cumulant`](#lem-cumulant), and [`lem-reference`](#lem-reference) the action $\bar U$ of the free values of $\bar\theta$
   satisfies, for the given data,
   $$
         \bar U''(\chi,\chi)\ge c\sum\big(X|\nabla\chi|^2+m_1|\chi|^2\big),
   $$
   and its entries are at most $X(\log X)^C$, with exponential decay. The field known beyond $h_1$ does not
   matter for the mass, which comes from the scale $g$.
   Here $\bar\theta$ is in the set $\mathcal K$ of [`lem-local-frame`](#lem-local-frame), with gradients of at most
   $\varrho=X^{-1/2}(\log X)^{C_2}$. Let $\mathcal K_\lambda$ be the same set with $\lambda\varepsilon$ and
   $\lambda\varrho$ in place of $\varepsilon$ and $\varrho$.
4. *Two outer fields.* Let $e,e'$ be two independent samples of the field in $B$, given the data.
   Let $\mu,\mu'$ be the laws of $\bar\theta$ inside $B$ for these two fields. By the full law and Markov's
   inequality both give $\mathcal K_{1/4}^c$ a mass of at most $k^{-q}$, outside an event of probability $k^{-q}$ for
   $(e,e')$. For a smooth action on $\mathcal K$ take a smooth extension agreeing with it on $\mathcal K_{1/2}$ and having mass outside $\mathcal K_{1/2}$ at most $2k^{-q}$ after normalisation. Indeed cut off its positive density between $\mathcal K_{1/2}$ and a slightly larger compact subset of $\mathcal K$, then add a sufficiently small smooth positive background away from $\mathcal K_{1/2}$. This changes the laws in variation by $O(k^{-q})$.

   Run the two stationary diffusions on the compact product group with these extended actions and the same right multiplication noise $\vartheta\circ\sqrt2\,d\beta$. Up to time $T=C_4\log k$ both stay in $\mathcal K_{1/2}$ except with probability $O(k^{-q+C})$. To see this, use a time grid of mesh $k^{-P}$. At grid points use stationarity and the $\mathcal K_{1/4}$ bound. Stop each interval at exit from $\mathcal K_{1/2}$. Until exit the drift is polynomially bounded by the local score estimates, and each embedded coordinate has bounded quadratic variation per unit time. Exiting requires displacement at least $c\min(\varepsilon,\varrho)$ in some coordinate. Choose $P$ to dominate the drift and make $k^P\min(\varepsilon,\varrho)^2$ grow as a positive power. The exponential martingale inequality and a union bound over coordinates and intervals then suffice. Choose the initial exceptional exponent larger than the resulting polynomial loss.

   *The difference.* Write $\vartheta'_x=e^{\chi_x}\vartheta_x$. The noise acts from the right, so it cancels in
   $\vartheta'\vartheta^{-1}$, and $\chi$ changes by the drift only. Let $w_x=e^{-a\,d(x,A)}$ with the distance in
   units of $g$. The elements $\chi_x$ and $w_x^2\chi_x$ commute, and so do rotations in different cells. Integrate
   along the curves $e^{s\chi}\vartheta$. Hence
   $$
      \tfrac{d}{dt}\,\tfrac12\sum_xw_x^2|\chi_x|^2
        =-\int_0^1\bar U''_{s}(\chi,w^2\chi)\,ds+\mathcal R .
   $$
   Use the bi-invariant metric. After parallel transport to the same frames the interpolation of two neighbouring endpoint pairs has distance at most $(1+C\varepsilon^2)$ times the maximum of their two endpoint distances. Indeed the two endpoint derivatives of short geodesic interpolation have norms at most $(1-s)(1+C\varepsilon^2)$ and $s(1+C\varepsilon^2)$ by the Jacobi equation with bounded curvature. Integrate them along the short arcs joining the neighbours. This also controls distances from the centre of each ball. Thus the interpolant stays in $\mathcal K$ for small $\varepsilon$ wherever both endpoints obey the same constraints.

   *The exterior change in the integrated drift.* On a common product chart it suffices to compare the local factors before integrating $v$. Write $U_0,U_1$ for the actions at the two exterior values at the same rotation, including the log densities in the common coordinates. For $U_t=(1-t)U_0+tU_1$, $\Delta=U_1-U_0$ and an interior derivative $\partial_x$ one has
   $$
       \partial_x(\bar U_1-\bar U_0)=
       \int_0^1\{\mathbb E_t\partial_x\Delta-
                    \operatorname{Cov}_t(\partial_x U_t,\Delta)\}\,dt .
   $$
   The identity follows by differentiation on the common product. Both bounds of (H) for the $v$ Hessian persist by convexity. If the changes of factors have derivative sums at $y$ bounded by $k^C e^{-d(y,B)/L}$ and the mixed derivative rows of $\partial_x U_t$ by $k^C e^{-d(x,y)/L}$, (8) bounds the covariance by $k^{C'}e^{-d(x,B)/L'}$, since the two distances and the distance in (8) add to at least $d(x,B)$. The first term has this bound directly. Summing with the weights gives $|\mathcal R|\le k^Ce^{-aD}$ for $aL'$ sufficiently small, allowing polynomial losses near the boundary. This interpolation requires no path of admissible exterior fields. Its use still requires a common chart for the two actions along the rotation arcs, and the indicated locality in the exterior arguments of the factors.

   *The weights.* As in the estimate of Combes and Thomas,
   $$
      \bar U''_s(\chi,w^2\chi)\ge\bar U''_s(w\chi,w\chi)-a^2X(\log X)^C\sum_xw_x^2|\chi_x|^2 ,
   $$
   because the form is symmetric and the terms of first order in $a$ cancel. For $a=X^{-1/2}(\log X)^{-C}$ the last term
   is at most half of the mass term in 3. So the sum $Y=\sum w^2|\chi|^2$ satisfies
   $\dot Y\le-m_1'Y+k^Ce^{-aD}$ with a constant $m_1'>0$, and $Y_T\le k^{C}(k^{-m_1'C_4}+e^{-aD})$. Here
   $aD\ge k^{C_0-1}$. For a large $C_4$ this is at most $k^{-q'}$, with any $q'$.
5. *Variation.* Enlarge $A$ by the neighbourhood needed in step 6 before applying step 4. In the further collar of width $\sqrt X$ the weights are bounded below, so the two configurations there have distance at most $k^{-q'/2}$ up to a fixed factor, with the stated exceptional probability. Couple their exteriors by this construction and resample the interior of $A$. For a pair of exteriors write $u,u'$ for the two unnormalised negative log densities on $A$. Let $D$ consist of interior values which give a configuration in $\mathcal K_{1/4}$ with at least one exterior. With both exteriors themselves in $\mathcal K_{1/4}$ away from the join, every such value is admissible in $\mathcal K_{1/2}$ for both, since the joining gradients change by $O(k^{-q'/2})$. Average the two probabilities of $D^c$ over the coupling. Their sum is at most $2k^{-q}$ by the marginal laws, apart from the discarded pairs.

   To bound the oscillation, move between two interior values of $D$ along the short arcs above. They give admissible configurations for both exteriors. Integrate the difference of the two interior scores along these arcs. Up to distance $\sqrt X$ the Hessian row sum and the coupled distance give a cost $k^Ck^{-q'/2}$, provided the interpolations are in the common chart. Beyond that distance use the comparison in step 4 with the intervening collar as the common region. This costs $k^Ce^{-c\sqrt X/(\log X)^C}$. If the resulting oscillation is $\delta$, integration bounds the ratio of the densities normalised on $D$ between $e^{-\delta}$ and $e^\delta$. Hence the averaged variation is at most $e^\delta-1$ plus the discarded probabilities.
6. *One pair of shells.* Step 2 must give the conditional law on the inner shell up to an error smaller than every power of $1/k$ given the enlarged rotation data there, uniformly in the outer condition on the retained sets. To restore both microscopic shells one needs the **joint** replacement in 5 of `lem-reached-data`. For a product of two kernels on the enlarged reached shells, dependence in variation contracts. An averaged variation error $\epsilon$ in the joint law with the observed data preserved adds at most $3\epsilon$, by comparison of the joint law and its two marginals. These statements apply to disintegrations averaged over the data. Markov's inequality with a doubled exponent gives the asserted exceptional probability.
7. *Separation.* For the localised forward rules let $D_0$ denote the common observations and $A,B$ two complete microscopic separators with their seeds. Given $D_0$ the joint law of the inner and outer endpoints is obtained from the law of $(A,B)$ by applying the product of the conditional laws of the inner endpoint given $A$ and the outer endpoint given $B$. Indeed every plaquette, seed and observation lies on one side of a separator or in it. The same kernels send the product of the two shell marginals to the product of the endpoint marginals. Consequently the bound of step 6 suffices with one pair. A variation estimate of $1/4$ alone would give no pointwise bound on the $\sigma_i$ in `lem-chain`.

*Corrections.* Earlier versions used the raw links as known data and revealed the fine field next to the sides, with
(V79). This needed a comparison next to an edge of the known row. Another version used the covariance estimate (8) of
[the local RG note](YM4_Local_RG.md) with weights on the set $\mathcal K$. Its proof holds for products of balls only.
The bounds on the gradients couple neighbouring cells, and then the boundary term need not have a sign. Steps 4 and 5
above do not use it, nor (V76). In step 2 the estimate (8) is used for the variables $v$, which run over a product.

*The sum over the columns.* I have gone through `lem-chain`, `lem-count` and `lem-tube`. In the crossed case the
numerator is at most $Z^2$ and at most $4^mQ_{\rm pair}(H\mid\cdot)$, and the geometric mean gives the stated
bound. In `lem-tube` the exponent of $a_k$ in the sum is $2\kappa'(1-\alpha)-2$, which is positive for $\kappa>1$
and small $\alpha$. The cells are the columns of $V_l$ in the tube, in any fixed order. Each step conditions on $V_l$
outside the tube and in the earlier columns. These are the masks of input 1. They are fixed sets, and `est-R` is used
for each of them separately.

*Conditional conclusion.* If `lem-start` and the masked iteration (V54) hold with the required joint laws, input 1 is used directly at every radius from $k^Cg$ on. No recursion with input 2 is needed. Subject to the single-path bound of `lem-count` and `est-R` with $\kappa>1$, the martingale sum in `lem-tube` gives (H1''). The remaining passage is `lem-germ` with its stated loop class.

*The last passage.* I have gone through `lem-comm` and `lem-germ`. They start from functions of $\mathcal Y_k$, which is
$V_l$ outside the tube. It is computed from raw links at distances of at least $g/2$ from the sphere and from seeds,
which are averaged. In `lem-comm` the layer costs a distance of $Cl\eta_l$, which is less than $g_k/l$. So no further
input is needed. The result is for almost every ergodic state, as `lem-ergodic` says, and for the loop class of
`q-loops`.

<a id="lem-local-frame"></a>**Local frames required in `lem-start`.** Let $K=k^{\kappa}$ with
a small fixed $\kappa>0$. For $x\in S$ let $W_x$ be the square of side $Kg$ about $x$. There is a function $O_x$ of
the two sides over $W_x$, with values in $\operatorname{Ad}G$, that changes under gauge transformations of the sides
like the transport $P_x$ across the tube at $x$. For every $\varepsilon>0$ and every $q$
$$
      \mathbb P\big(|\operatorname{Ad}P_x-O_x|>\varepsilon\ \text{for some }x\text{ in the region}\big)\le C_qk^{-q}
$$
in the full law. Here the region has a power of $k$ cells.

*Why this is needed.* The region of `lem-start` is wider than $X_k$ cells. Over such distances the holonomies are
not small, and no gauge makes the whole field small. So "a neighbourhood of the identity" has a meaning only in
local frames.

*What can be localised.* For the measured relative frame $H=U_-^{-1}\operatorname{Ad}_P U_+$ of [`lem-frame-window`](#lem-frame-window) take $B=k^\gamma$ with $\gamma<\kappa$ and apply the comparison on a patch inside $W_x$. The stated $L^p$ estimate there, with $p$ arbitrarily large, gives an exceptional probability smaller than any prescribed power, also after summing over polynomially many patches. On the event of sufficiently small error one may use nearest projection on the compact adjoint group in its tubular neighbourhood. Left and right multiplication are isometries, so this projection is equivariant wherever it is unique. Off that neighbourhood keep the failure event. A choice of a maximiser at every singular matrix need not be equivariant.

   The comparison frames $U_\pm$ use the retained history. A bound in those frames is not a bound for an independently prescribed $P_x$ with a centre measurable in the two sides. Nor does smallness of the plaquettes of $V_l$ alone imply smallness of a transport over $g/a_l$ links. To use the estimate for the soft angles one has to identify their endpoint frames with the measured ones or control the changes of frame.

*The set $\mathcal K$.* It consists of all $\bar\theta$ in the balls of radius $\varepsilon$ about $O_x$, in
$\operatorname{Ad}G$, with gradients of at most $\varrho$ between neighbours. The differences $\nabla\chi$ and
$\nabla\theta$ are covariant, with the transports of the sides. The form in step 3 of `lem-start` is then local, and no
gauge on the whole region is used.

*The centre of $G$.* Multiply all links that cross from the side $-$ and the field above to the side $+$ by one
element of the centre. This changes no known link and no plaquette. So the sides do not determine the common
central factor of the transports $P_x$, and for the links themselves distant cells of the tube **are** dependent.
This is why the records $C(D)$ have to be used. They contain the links modulo the centre and the plaquettes, and
do not see this factor. The adjoint transports $\operatorname{Ad}P_x$ and all steps of `lem-start` are functions of
them. Nothing is lost for (H1''). The layer is a box times an interval and is simply connected, and the
packet $F$ is gauge invariant. So by 6 of `lem-reached-data` $\mathbb E[F\mid Y]=\mathbb E[F\mid C]$ with the
records $C$ of the layer, and the martingale runs over the coordinates of $C$, as in `lem-middle-fill`. A known
column is known as a record.

The probability estimate of `lem-frame-window` applies to its measured frame. For another angular variable the identification above is needed before applying (V78).

<a id="lem-full-mass"></a>**Constant rotations of two finite banks in the straight history.** We specify the quadratic form since the estimate depends on which variables are minimised. Use [the edge block](#lem-edge-block), writing $N=g/a_l$, $H=\lceil l^{34}\rceil$, $C_5>400$ and $K=k^\kappa$ for a sufficiently small fixed $\kappa>0$. Take two disjoint held banks of diameter $O(KN)$ and separation at least $cN$ on the cover. Use the product in time of the interval $[-H,H]$ with two spatial caps with rounded outer boundaries, as in the proof of (Edge1) in [the sphere note](YM4_Sphere_Localisation.md). Assume uniform graph charts of radius $cN$ and reach at least $cN$, with a facing portion of area comparable to $(KN)^2$ at separation comparable to $N$. In the spherical application the facing portions are asymptotically parallel since $Kg\to0$. Denote their union by $\mathcal D$. Let $S$ be the minimum of $Q_l$ with these links prescribed and all other links free, as a matrix on the prescribed data. Use scaled link logs $A$ in the common frames constructed below. Define
$$
     \mathcal M(h,h)
        =\left.\frac{d^2}{dt^2}\frac12
        (A_-,\operatorname{Ad}_{\exp(th)}A_+)^t S
        (A_-,\operatorname{Ad}_{\exp(th)}A_+)\right|_{t=0}.
$$
In this formula the pair denotes a column. For $M$ sufficiently large in the straight construction and a constant $c>0$ independent of $k$,
$$
        \mathbb P\{\mathcal M\not\ge cK^2 I\}\le C_q k^{-q}
           \quad\text{for every fixed }q.                                      \tag{FM}
$$
The probability is that of the original Wilson sequence with its auxiliary history on the fixed comparison cube. The estimate concerns a simultaneous rotation of one complete bank. We do not use an identification of this Hessian with a pointwise density of the Hessian of a partially constrained integral.

*Proof.* Put $b=1/128$, $P=k^b$ and begin the reverse calculation at $a_i\asymp Pg$. Choose $\kappa<b/100$. Work in the window of [`lem-current-steps`](#lem-current-steps). All links at all levels are scaled by $\sqrt{X_l}$, including the increments in forest gauge. By the bounded increment of the strength the change from $X_j$ to $X_l$ is relatively $O_M((\log k)/X_l)$. Write $n_*=l-i$ in block units, $M^{n_*}\asymp PN$. Choose $\sigma>0$ with $4\sigma(C_5+1)<b/16$, then $M$ as in (4) below. At the top use a tree on a box of radius $(\log k)^5$ top meshes and extend by identity. The scaled tree logs are at most $(\log k)^{C}$ except on an event of probability smaller than every power by step 4 below. The same step compares the Wilson law with the regular draws on this box, losing $O_M((\log k)^3)$ top meshes in all. For these draws use an auxiliary period of side between $8(\log k)^5$ and $16(\log k)^5$ top meshes with integer rounding. In the comparison with the large period use cover readings with all lifts on the auxiliary quotient. Records differing by a winding must reach the edge of the common chart and are included in the log error there. Finite corrections on the auxiliary period are exponentially small in its shortest side. The number of variables through the whole window is now polynomial in $k$.

1. *Coupling the regular draws.* In one step let $x$ be the scaled parent logs, $z=\sqrt{X_l}v$ the independent integration coordinates of the forest and $D$ the derivative of the child logs at the flat saddle in the frames of (3). Put $H_0$ equal to the flat input precision in strength-divided units. In these coordinates the regular conditional action and the child logs have the form
   $$
          \tfrac12 z^t H_0 z+R(z,x)+c(x),\qquad
          D x+I_{\rm f}z+E(z,x).
   $$
   The injection $I_{\rm f}$ fills in zero tree entries. On boxes of any fixed polylogarithmic radius in $(x,z)$, $\partial_z R$, its first derivatives, $E$ and its first derivatives are $O_M(k^{-1/9})$ in exponentially weighted rows, for sufficiently large $k$. Indeed (F1) gives the mixed bound after division by $X_l$. Taylor expansion about zero using the third derivatives gives the other Hessian bound with cost $C_M(\log k)^C/\sqrt{X_l}$, and the first derivative at $z=0$ has only the lower order contribution. Taylor expansion of the identified child links gives the stated estimate for $E$. The weighted bounds follow by summing from the differentiated slot as in (F). Here $X_l\gtrsim k^{1/4}$ suffices.

   Extend $R$ and $E$ by composing their arguments with smooth equivariant radial truncations, separately at each link, equal to the identity up to $(\log k)^B$ and bounded by $2(\log k)^B$. Choose $B$ larger than the exponents of the top and fluctuation bounds. The estimates used below persist, including the diagonal term from differentiating the truncation twice in $z$. In particular the extended action is uniformly strictly convex. At fixed parent simulate its law from the infinite past with
   $$
       dz_t=-(H_0 z_t+\partial_z R(z_t,x))\,dt+\sqrt2\,dW_t .
   $$
   Drive the flat draw $z_t^0$ with the same noise and omit $\partial_z R$. Use independent Brownian motions at different steps. The stationary solutions are limits from zero initial data by synchronous contraction, with the indicated invariant densities by integration by parts. In weighted rows the propagator of $H_0$ decays as $C_M e^{-c_M t}$. In fact conjugation by $e^{\lambda d(\cdot,f)}$ changes the operator norm by $O_M(\lambda)$ by [IV, the precision estimate](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2827). Taking matrix entries and summing at a smaller exponent proves the claim. The same proof applies to the time-dependent linearisation of the extended equation. Duhamel's formula gives
   $$
       \sup_e|z_e-z_e^0|\le C_M k^{-1/9}.
   $$
   The derivative of $z$ in $x$ and the derivative of $z-z^0$ in the driving noise have exponentially weighted row sums at most $C_M k^{-1/9}$. For the first integrate the propagator against $-\partial_x\partial_z R$. For the second use the difference of propagators, bounded in these rows by $C_M k^{-1/9}(1+t)e^{-c_M t}$ at lag $t$, and take the second norm in time per noise coordinate. These differentiations can first be made on a finite interval with smooth Cameron–Martin shifts. The bounds are independent of its length and pass to the stationary limit by the integral equations.

   On the polynomial period the stationary law assigns probability smaller than every power to the complement of the integration balls of `lem-current-steps`, by the last coupling and the flat one-coordinate tails. Restricted to these balls it gives exactly the regular conditional law when the parent stays in the chart. The deterministic sup contraction in step 1 below keeps every parent within the truncation radius on the retained event. Thus the extended draws can be used with a total variation error below every power. This restriction is made **after** the derivative calculation.

2. *Comparison in linear readings.* Start both extended and linear draws at zero. The derivative of the nonlinear step in the parent is $D$ plus a matrix with weighted rows $O_M(k^{-1/9})$. Its derivative in its own noise differs by that much from the linear one in the time norm just described. Telescope a product of $m$ such derivatives by replacing one factor at a time. By (4) and (5) below, the derivative of the difference of the two final fields with respect to the noise $m$ steps back has weighted rows at most
   $$
        C_M (1+m) k^{-1/9} M^{(-1+2\sigma)m}.
   $$
   A missing factor $M^{-1+2\sigma}$ costs a fixed $C_M$. On a face class use the column count of (5) with a factor $C(\log k)^3$ for the rows. For the class $0$ use the count $C H^2 M^{2m}$ instead. For a deterministic unit vector $J$ on one such class let $Z_s=b_s J^t A/\sqrt N$ with $b_s$ as in (6), and write $Z_s^0$ for the linear reading. The two zero-start means vanish by conjugation symmetry. The Gaussian Poincaré inequality in the driving noises and its application to powers as in step 2 below yield
   $$
       \|Z_s-Z_s^0\|_p\le C_{p,M} k^{-1/10}\sqrt P\, M^{2\sigma n_*},
       \qquad \|Z_s^0\|_p\le C_{p,M}(\log k)^C\sqrt P\,M^{2\sigma n_*}.
   $$
   Indeed for a face the sum is bounded by $C(\log k)^C N^{-1/2}\sum_{m\le n_*}M^{(1/2+2\sigma)m}$. For class zero the corresponding bound is $C(\log k)^C H^{7/2}M^{2\sigma n_*}/\sqrt N$, which is smaller. The Poincaré argument follows also by projecting the time noises onto finite orthonormal systems and passing by conditional expectation.

   Restore the true top data on the retained event. Their effect on each reading is at most $C_M(\log k)^C P^{-1} M^{2\sigma n_*}$ by (4), since $b_s\|J\|_1/\sqrt N\le C(\log k)^C N$ on faces and $C H^{7/2}\sqrt N$ in class zero. The same bound applies to restoring a flat top field in local tree gauge. For this last assertion take the cover free field with covariance $Q_i^\dagger$ on transverse fields. The diagonal is uniformly bounded by the inverse-square symbol in four dimensions. Tree paths on the top box cost a power of $\log k$ in every fixed moment. Outside that box extend the site change by zero in additive gauge coordinates. Its log amplitudes have uniformly polylogarithmic moments there as well. One can use the cover linear chain in place of the period chain on the smaller box. Indeed $D$ and $H_0^{-1/2}$ have exponentially summable rows, the latter by integrating the conjugated heat kernel against $t^{-1/2}/\sqrt\pi$. Periodise the linear kernels and couple the independent driving noises on the common box. The tails outside the successive collars of width $(\log k)^3$ cost $C_M k^C e^{-c_M(\log k)^3}$ in each fixed moment by the derivative row bounds. The same estimate applies to replacing localised site frames by the untruncated ones at the linear level. The full linear chain has the flat covariance $Q_l^\dagger$ on final cycles by [the stationary identity (NT)](#lem-increment-sum). To see the marginal assertion, integrate the quadratic chord in the output variable, whose normalisation is translation invariant. A change of section adds a gradient to the input and translates the output by the corresponding gradient, leaving the quotient integral unchanged. One can first take periodic Fourier sums excluding the common constant modes, then pass to the cover by local integrability at zero. Equivalently the normal equations and completion of squares apply at each nonzero block momentum.

   Consequently for every separated pair of patches the $L^p$ error in their bilinear form is bounded by $C_{p,\epsilon}N^\epsilon k^{-b/3}$ using (6) and Hölder on the singular vectors. Indeed the product of the top error with the bound on the other reading costs $(\log k)^C P^{-1/2}M^{4\sigma n_*}$. Omitted deep links and discarded events cost less than every power, using bounded logs and polynomial sizes on the Wilson side and the moment bounds on the linear side. The caps admit $O(K^3)$ patches each. Choose $\epsilon$ small after $C_5$ and sum over pairs. This compares the entire matrix with the flat one with an error bounded in each $L^p$ by $C_p k^{-b/5}$. The estimates hold componentwise after inserting $\operatorname{ad}_h^2$ on one bank. In particular they do not assume a likelihood comparison for an array of $N^3$ readings.

3. *The flat lower bound.* Use the two cycle spaces with covariance $G=Q_l^\dagger$. Whiten each separately and take singular vectors for the cross covariance, with singular values $\rho_j$. The Schur minimum on their coordinates is precisely the inverse joint covariance. In each pair the mixed term is $-c_j u_j\cdot v_j$, $c_j=\rho_j/(1-\rho_j^2)$. Thus the expectation of the rotation Hessian in direction $h$ is
   $$
      -\operatorname{tr}(\operatorname{ad}_h^2)\,I,\qquad
                 I=\sum_j\rho_j^2/(1-\rho_j^2).
   $$
   The coefficient is uniformly positive on the unit sphere by simplicity.

   First $I\ge cK^2$. Place $cK^2$ pairs of equal nonnegative smooth bumps of diameter $\varepsilon N$ in the two facing portions, at separation comparable with $N$ within each pair and with centres a sufficiently large fixed multiple of $N$ apart between pairs. Use the same tangential curvature component in each pair. In lattice units use weight $N^{-1}$ on row plaquettes times the rescaled bump. By the [constant flux jet](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2311) the leading cross kernel off zero for a plane with orthonormal axes $e_1,e_2$ is
   $$
      -(\partial_{e_1}^2+\partial_{e_2}^2)(4\pi^2\kappa_l |x|^2)^{-1}.
   $$
   Its remainder is $O((1+|x|)^{-5})$ by annular summation of the order-one remainder of the symbol, as in [the packet comparison](../Archive/04-Wilson-RG/YM4_Packet_Suppression.md). The leading kernel is positive on the normal axis, uniformly so after scaling on a small cone about it. For a noncoordinate tangent plane use the corresponding linear combination of plaquettes. Thus the paired entries are bounded below. For the variance of one bump take first the curl adjoint of the coefficients. Its entries are $O(N^{-2})$ on $O(N^3)$ links and the restricted inverse kernel has row sum $O(N)$ on the patch. This gives $O(1)$. The cross entries between distinct patches on one side are bounded by $C(1+\text{separation}/N)^{-4}$. Hence the two synthesis maps from the coefficient space of bumps into the cycle spaces have bounded norms. The sum of the squared paired entries is at most a constant times $\sum_j\rho_j^2$, giving the claim.

   A coarse estimate suffices for the largest $c_j$. For a finite energy transverse potential $A$ multiply by a cutoff equal to one on the first bank and zero on the second, supported within $cN$ of the first and with gradient at most $C/N$. The support has at most $C K^3N^4$ sites, since $H<N$. The product rule and four-dimensional lattice Sobolev give
   $$
       \|d(\chi A)\|_2^2
            \le C\|dA\|_2^2+C N^{-2}(K^3N^4)^{1/2}\|A\|_4^2
            \le C K^{3/2}(A,QA).
   $$
   Apply this to the minimum extension of prescribed periods on the first bank alone. The energy for the same periods with zero periods on the other bank is therefore at most $C K^{3/2}$ times the one-bank energy. In whitened coordinates the ratio in a singular direction is $(1-\rho_j^2)^{-1}$. Consequently $\max c_j\le CK^{3/2}$ and $\sum c_j^2\le CK^{3/2} I$.

   The centred entries of the flat Hessian are sums of independent centred quadratic forms on the pairs, with squared coefficient sum at most $C K^{3/2}I$. Diagonalising each form and expanding the even moments gives $L^{2q}$ norm at most $C_q K^{3/4}\sqrt I$. Relative to the mean this is $O_q(K^{-1/4})$. Since the colour dimension is fixed, Markov's inequality with arbitrarily high fixed moments gives a lower bound $c K^2 I_{\mathfrak g}$ except with probability $O_q(k^{-q})$. Step 2 transfers the bound to the Wilson law. $\square$

*Scope.* This proof uses the entire constrained minimum of two finite caps and a common gauge for the pair. A square contribution cut out of the inverse on a larger graph is generally different from the inverse computed on the square. Nor does the proof permit rotating a bank while leaving arbitrary joining links of a mask unchanged. The comparison with that Hessian is addressed in [the reference calculation](#lem-reference).

<a id="lem-current-steps"></a>**An edge current in the straight history.** Fix $C_5>0$, $0<\gamma<1$ and
$k^{-C_5}g\lesssim a_l\le\varrho\le k^{-\gamma/2}g$. Consider one tangential square of side $g$ and the part of the spatial row at distance at most $C\varrho$ from its edge surface. Let $J$ be a deterministic array of coefficients supported there with
$$
              \sum_e|J_e|^2\le(\log k)^C a_l/g .                                \tag{1}
$$
This is the estimate on **one dyadic strip** for a density bounded by $C g^{-3/2}\varrho^{-1/2}$, since the coefficient on a link is the density times $a_l^2$ and there are at most $C g^2\varrho/a_l^3$ links. Choose the auxiliary ratio $M=L^n$ in [IV, choice of constants](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2454) sufficiently large after $C_5,\gamma$. Use the same straight history at all the levels below. There is a choice of frames, common to all these currents and described below, in which the scaled logarithms $A_e=\sqrt{X_l}\log V_l(e)$ satisfy, on the fixed comparison cube,
$$
        \left\|\sum_e J_e A_e\right\|_p\le C_p k^{-c_\gamma}                     \tag{2}
$$
for every fixed $p<\infty$. The coefficients may be scalar, with the norm on the left taken in the Lie algebra. This statement concerns logarithms in the indicated frames. It does not replace a prescribed transport by a different one in an observable.

*Proof.* Take $\beta=\gamma/32$ and stop the reverse iteration at the coarser end $a_i\asymp k^{-\beta}g$. Write $N=l-i$ in ordinary block steps. Then $M^N=a_i/a_l\le C k^{C_5}$, and $X_j\asymp X_i$ throughout the window by `p-strength` and [the bounded increment](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3167). All indices here are comparable to $k$. In the ordered limit the initial projection and any change of classical prescription are outside this window.

1. *The regular kernels.* Use the forest variables of [(F1)](#lem-factors). At each step use the normalised integral over the fixed balls $|v_e|\le u=(\log k)^{10}/\sqrt X$ on the whole comparison period. This integral is an auxiliary probability kernel. Its input in the reverse direction is a parent field $V$ in a small identity chart. Send the resulting child to the frames
   $$
          U_{zz'}^{\,G}=G_z(V;1)\exp(v_{zz'})\Xi_{zz'}(V)G_{z'}(V;1)^{-1},
   $$
   with $v=0$ on tree links. Here $G$ is [the identification of bundles in IV](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2022), with the identity as reference. It acts at sites, so all link products transform by their two endpoint factors. For a local choice at $z$ evaluate the site formula with $V$ set to one outside a ball of radius $d=\lceil(\log k)^3\rceil$ about $z$. By the support series and its derivative bound [following the identification](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2033), this changes the site map and its first derivative rows by $O_M(e^{-c_M d})$. Indeed terms affected by this completion have a determining set reaching the boundary. The completed arrays are in the same small chart.

   Write $T_e(v,V)=\log U_e^{\,G}$ and $[e]$ for the parent cell of $e$. In parent mesh units the derivative in $V$ at $v=0$ has row sum at most $C/M$ before localisation, by [the smooth link estimate](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2031). The sup norm bound for a linear map into a fixed dimensional space bounds the sum of the block norms of its row, by applying it to each output component. The same derivative has a row sum bounded by $C$ with a fixed small exponential weight by the free block expansion [IV, local bounds](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2483) and the expansion of the endpoint matrices. These two bounds precede the losses for the precision. Interpolate them with exponent $\sigma>0$. The derivative of the conjugated $\exp v$ costs $C_M u$ and the logarithm is taken in a fixed smaller chart. Consequently, for $k$ large at fixed $M$,
   $$
       \|\partial_{V_f}T_e\|\le C_\sigma M^{-1+\sigma}e^{-c_\sigma d([e],f)}
               +C_M(u+e^{-c_M d})e^{-c_M d([e],f)}.                         \tag{3}
   $$
   In the truncation error use half of the tail for distance. The derivative in $v$ is diagonal in links and bounded. In particular the sup norm of the child logarithms is at most half the parent sup norm plus $C_M u$, for $M$ large. The kernels stay on the chart.

2. *Differentiating a conditional mean.* Denote one such kernel by $P$. For a function $F$ of the child logs let $p_e$ bound its partial derivative in slot $e$ throughout the chart. In parent log coordinates differentiation on the fixed product gives
   $$
     \partial_f P F=\mathbb E\sum_e\partial_e F\,\partial_f T_e
                     -\operatorname{Cov}(F,\partial_f S).
   $$
   The covariance includes the derivative of the normalising integral. In `p-convex` use the weight based at $f$ on the solution with source $\partial_f S$. By (F1) its weighted gradient norm is at most $C_M(u+X^{-1})$, since the inverse costs $C_M/X$. Pair with the gradient of $F$. Thus
   $$
     |\partial_f P F|\le\sum_e p_e D_{ef},\qquad
     \sup_e\sum_f e^{\lambda d([e],f)}D_{ef}\le M^{-1+2\sigma}.              \tag{4}
   $$
   Here $D$ is a nonnegative deterministic majorant. To take the weighted sum use (3) and the covariance bound entrywise, with $\lambda>0$ smaller than the two decay rates. The constant multiplying $M^{-1+\sigma}$ is independent of $M$, since the parent grid has bounded site density. First choose $M$ large, then $k$ large at fixed $M$. In particular the term $C_M u$ is paid at each step, without multiplying $C_M$ through the window.

   On this same product the $L^p$ norm of $F-PF$ is at most $C_{p,M}X^{-1/2}\|p\|_2$. For $p=2$ use the Poincaré inequality of `p-convex`. For exponent $2q$ apply it to $|F-PF|^q$ and bound the gradient by $C_Mq|F-PF|^{q-1}\|p\|_2$. Hölder and induction on dyadic exponents give the assertion, coordinate by coordinate for vector values.

3. *Iteration.* Starting at the finest row take $p_e=|J_e|$ for the unscaled logs. For $m$ steps let $D^{(m)}$ be the product of the majorants in (4). Then
   $$
     \sup_e\sum_f e^{\lambda' d([e]_m,f)}D^{(m)}_{ef}\le C M^{(-1+2\sigma)m},
         \qquad
     \|(D^{(m)})^t p\|_2\le C_M M^{(1/2+2\sigma)m}\|p\|_2 .                   \tag{5}
   $$
   In the first bound, distance in units of the last grid is bounded by the sum of the successive distances with factors $1,M^{-1},\ldots$, plus a bounded rounding error by the geometric sum. For the second, restrict the rows of the matrix to the original spatial row. At most $C M^{3m}$ original links have the same last cell. Sum the exponential bound down a column and use Schur's inequality. The intermediate arrays need not be confined to a spatial row.

   Telescope by conditional expectations along the reverse draws. The sum of the $L^p$ norms of the centred differences for the **scaled** reading is bounded by
   $$
       C_{p,M}(\log k)^C M^{2\sigma N}\sqrt{a_i/g},
   $$
   by (1), (5) and comparability of the strengths. At identity parent data the mean of each child log after any number of steps is zero, since the entire construction respects simultaneous conjugation and the Lie algebra has no invariant vector. For coarsest logarithms of sup norm at most $C k^\beta(\log k)^C/\sqrt{X_i}$ the remaining mean is therefore bounded by
   $$
      C_M k^\beta(\log k)^C M^{(-1+2\sigma)N}\|J\|_1
        \le C_M(\log k)^{C'} k^{2\beta+2\sigma C_5}\sqrt{\varrho/g}.
   $$
   We used $\|J\|_1\le C(\log k)^C\sqrt{g\varrho}/a_l$. Choose $2\sigma C_5<\beta/4$. Both bounds are negative powers of $k$, uniformly over the allowed strips.

4. *Return to the Wilson law.* We give the comparison because the conditional means in step 2 cannot be used merely by declaring a region regular. Work at finite cutoff and fixed compatible period. On any polynomial number of specified sites in the window the following properties fail with probability $O_q(k^{-q})$ for every $q$.

   * Every plaquette there has defect at most $t_j=(\log k)^6/\sqrt{X_j}$ and each chord displacement is at most $C_M t_j$.
   * In the $k^{40}$ enlargement there are no fixed-threshold defects. On the whole period use the count of `p-sparse`.

   For the first assertion take a compatible short cube of side comparable with $(\log k)^2 a_j$ in `p-bad`. The denominator costs $\exp(C(\log k)^9)$ and a defect costs $\exp(-c(\log k)^{12})$ on a passing field. A mandatory failure costs $\exp(-cX_j)$. For transfer to a specified central location use `p-forward` and `p-chess` as in `p-sparse`. The localisation error is $O(k^C e^{-c(\log k)^2})$, the shortening factor polynomial, and the fixed sixteenth root preserves decay faster than every power. For a chord use its normalised density directly. The second assertion follows with the original fixed thresholds. All estimates are uniform in the earlier depth.

   Start at $a_i$ on a box of side $C g$ with the reading in its interior. In a coordinate tree gauge the first assertion bounds all logs by $C k^\beta t_i$ there, by filling coordinate paths with at most $C k^\beta$ plaquettes per link. Extend by identity outside. For successive steps shrink the box by $C_M d$ parent meshes. This leaves the reading inside, since $\sum_{j\ge i}d a_j=O_M(d a_i)=o(g)$. Use the forest gauge with the already chosen parent frames, followed by the site change in step 1. This prescription on the smaller box uses only the matched parent links and the child links in its enlargement.

   Suppose the parent fields agree on the current box in these frames. In its interior express the true child in the forest coordinates centred at the **auxiliary** parent saddle, as in step 1. On the events just described these coordinates satisfy $|v_e|\le C_M t_j+O_M(e^{-c_M d})<u/2$ away from the ends of the matching region. Indeed in forest gauge each input link differs from the local flat extension of the deterministic output by at most $C_M t_j$ by filling the two fixed paths in the block. The gated gradient and the noise flow [IV, transport of the noise cost](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2701) change that output by at most $C_M t_j+O_M(e^{-c_M d})$, including the chord displacement. The stationary lift differs from the flat extension by the same bound. To see the latter, centre a tree at the link, bound the logs at distance $s$ by $C_M(1+s)^2 t_j$, and sum against the exponentially decreasing derivative rows of the lift. Use the tree only to distance $d$, where this bound is still small. Complete by identity there and use exponential matching for the rest. Return to the original parent frames by covariance of the forest lift.

   In the true conditional distribution restrict a box inside the matching region, including a collar of width $8d$, to the same product $|v_e|\le u$ as in the auxiliary integral. Restrict the adjacent exterior to the regular bounds above and impose the remote sparse count on the exterior with a fixed reserve. The price of these restrictions **averaged in the true law** is $O_q(k^{-q})$, since the total variation price of a restriction is its omitted mass. Choose the exterior requirements on held variables only. Plaquettes touching the free box are automatically below the fixed threshold because of the balls and the regular collar. In particular they never enter the sparse count. The choice variables of (4) of the local reverse calculation in the regular interior integrate out. These statements also hold when the completion of the common parent is random, since the preceding deterministic bounds are uniform over such completions.

   Compare the two restricted laws conditional on their respective exteriors. In the interior the potentials agree up to an additive constant and $O_q(k^{-q})$ in log ratios, by the patch comparison in `lem-factors` with range $d/20$ and the chord matching bound. More explicitly, after shortening, all differences are supported at the outer edge of the collar. Factors away from the free variables can be discarded. The replacement costs $C_M k^C e^{-c_M d}$ after summing from the free links, together with the relative error in (3) of the local reverse calculation. Keep this error outside the differentiated integrals.

   Fix two possible inner arrays and the two exterior conditions. Integrate the intervening collar. The change from one inner array to the other and the change of exterior give additive perturbations at opposite ends. Interpolate their coefficients separately on $[0,1]$. On the collar the Hessian is a convex combination of the four corner Hessians of `p-convex`, since all four joins are regular. The gradients of the two perturbations have polynomial norms and their supports have distance at least $d$. The mixed derivative of the log integral is their covariance, bounded by $C_M k^C e^{-c_M d}$ by `p-convex`. Integrating the mixed derivative shows that the oscillation in the inner array of the difference of the two log marginals is $O_q(k^{-q})$. Normalisation gives the same variation bound, uniformly in the retained exteriors. Marginalise the exteriors. No lower bound for the probability of an individual boundary value enters the argument.

   Couple the inner arrays by their common part, then apply the same local site change. At each step the true conditional kernel is the reverse of the straight history with its true parent marginal. Earlier draws in this order do not change it, by the Markov property in the scale index. The complementary probability of agreement is bounded by the sum of the averaged losses just estimated, also if the coupling is stopped at the first discrepancy. There are $O(\log k)$ steps. The log reading has polynomial size on failure by compactness, (1) and a bounded Borel choice of log. Thus the comparison costs less than every power in each fixed $L^p$. This proves (2). $\square$

*Frames.* Site changes leave the tree representative up to its root conjugation. The forest operation removes changes fixing the parent vertices, and the subsequent formulas commute with the common conjugation. The norm of the reading, and contractions in the same frames, are gauge invariant. The frames use the full history. For estimates in the full law one may use them when the quantity being estimated is invariant under these changes.

<a id="lem-edge-block"></a>**The two separated portions of the quadratic form.** We give the summation for the off-diagonal part of the flat minimum with two held banks. This treats the reaction on the lattice, including the two faces of the observed layer. In units of $a_l$ put $N=g/a_l\asymp k^{C_5}$ up to logarithms and $H=\lceil l^{34}\rceil$. Take $C_5>400$. All graphs in this calculation are finite on the cover, of size polynomial in $k$. Let $K$ be the held graph. In the neighbourhoods in question it consists of the two sides of the opening times $[-H,H]$, with all their links. Take two patches $E,F$ on opposite banks of diameter at most $cN$, at distance at least $c_0N$ from one another, with $c$ small relative to $c_0$. Allow a smooth spatial edge of reach at least $c_0 N$ with the induced lattice graph as in [the discrete edge calculation](YM4_Sphere_Localisation.md#passage-from-the-cone-bound-to-conditional-wilson-decay). Require this geometry in fixed smaller neighbourhoods of the two patches. The graph away from them may be different. Let $S_{EF}$ be the block between the two patches of the minimum of the flat form $Q$ at prescribed $K$ data. Use the [plaquette comparison and symbol proof](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2311) with straight embedding, so $Q$ has exponential rows, annihilates gradients and is uniformly equivalent to the curl form.

Write $E_0$ for the links within $O(H)$ spatial meshes of the edge and $E_s$ for the remaining dyadic classes at distance comparable with $s>CH$. Use only links within $u=\lceil(\log k)^3\rceil$ of one of the two time faces in $E_s$. Use the same notation at $F$. For every $\epsilon>0$, with $\|\cdot\|_1$ denoting trace norm,
$$
    \|S_{E_s F_t}\|_1\le C_\epsilon N^{-1+\epsilon} b_s b_t,
       \qquad b_s=1\quad(s>0),\qquad b_0=H^{5/2}.                          \tag{6}
$$
The omitted links contribute less than every power of $1/k$. The constants allow a fixed finite subdivision of the patches.

*Proof.* Work in the Hilbert space of cycles with norm squared $(j,Gj)$, $G=Q^\dagger$. Denote by $P_K$ the projection on the cycles supported in $K$. For a link $e$ put $q_e=Q1_e$ and $w_e=(1-P_K)q_e$. The minimum extension of $1_e|_K$ is $G P_Kq_e$ modulo gradients, since it has the prescribed periods on $K$ and its reaction is supported there. Equality of periods permits a vertex correction separately on each component. Thus
$$
    S_{ef}=Q_{ef}-(w_e,Gw_f).
$$
For an intervening complete band $D$ of width comparable with $N$ around $E$, separated by order $N$ from both patches, let $P_D$ denote the projection on the cycles of $D\cup K$ orthogonal to those of $K$. Up to entries smaller than every power,
$$
    (w_e,Gw_f)=(P_D w_e,G P_D w_f).
$$
Indeed truncate $q_e,q_f$ to cycles on neighbourhoods of radius $u$. Each row of $Q$ can be written as the sum of its entries times the loops closed by coordinate paths to the root, since it annihilates gradients. This follows first on every finite tree by summing the divergence over a branch, then by the exponential tails. The norms of the loops are polynomial in their lengths by the uniformly bounded diagonal of $G$. Apply the residual estimate of [`lem-hs`](#lem-hs) to these local cycles. Equivalently the two residual potentials can be made zero on $D\cup K$ by a gradient and the commutator of $Q$ with the cutoff across $D$ then pairs only exponentially long terms. The polynomial rank and path lengths are harmless.

For a unit vector $v$ of this band space put $A=Gv$. It is exact on $K$ and $QA$ is supported on $K\cup D$. In particular
$$
    \|P_D w_e\|=\sup_v |(QA)_e|,\qquad
    |(QA)_e|^2\le C\sum_p e^{-c\,d(p,e)} |(dA)_p|^2 .
$$
For the inequality fill the coordinate loops of the previous paragraph inside their boxes and use Cauchy–Schwarz. This proves the assertion about the omitted links since the curl vanishes on the occupied plaquettes.

Here are the scale estimates used to sum this bound. From a ball of radius $r$ to distance $R$ in a flat part the projection bound in [`lem-flat-transfer`](#lem-flat-transfer) is $C_\delta(r/R)^{2-\delta}$. Across a straight edge at scales much larger than $H$ it is $C_\delta(r/R)^{3/2-\delta}$ by [`lem-edge-transfer`](#lem-edge-transfer) with (V81) in the final cutoff square. They apply to any unit source outside the outer ball after projection off the held cycles. Indeed the cutoff proof uses only exactness on $K$ and stationarity off $K$ in the intervening annuli. The dual of the local curl array is a sum of elementary plaquette cycles with norm bounded by the second norm of its coefficients, by ellipticity. Thus these are bounds on the local curl norm without multiplication by a rank. Use inner radii at least $k^\xi$ for arbitrarily small fixed $\xi>0$, absorbing that loss into $\epsilon$. Inserting projections between scales costs $k^C e^{-c k^\xi}$ by the same residual estimate.

Two details matter for the thickness. At scales much greater than $H$ the primitive on the two time faces has the same limiting trace by the vertical sum in `lem-flat-transfer`. On the occupied spatial graph extend at each face by the bounded-slope reflection of [`lem-cone-transfer`](#lem-cone-transfer), keeping the primitive unchanged between the faces on the graph. The bounded path multiplicity estimate there applies at each time. The contribution of the thin region to the squared first derivative norm tends to zero by the uniform fourth norm of the potential and its vanishing rescaled volume. Hence the limiting cutoff calculation is the one for a half row. At scales much smaller than $H$ near a flat time face, the limiting occupied region is a solid half-space. There the potential is a gradient throughout the occupied part. Its primitive after subtraction of its mean converges strongly in $H^1$ there by local $L^2$ convergence of the potential. Extend it constantly in the normal direction on the free side using the converging face trace, then add the zero-trace correction of `lem-flat-transfer`. In the limiting cutoff identity the remainder is zero in the occupied half and is the vertical integral of the normal curvature in the free half. Odd tangential and even normal reflection gives the same flat exponent two. One loses only a bounded number of fixed ratios near the change of thickness, by fixing the ratio and then choosing the two thresholds for $H/r$. The same argument at the change from a face to an edge uses nested bands with a fixed spare ratio on recentering. No estimate at a corner of the solid region is needed.

Consequently for $e\in E_s$, $s>CH$, the squared bound is at most
$$
     C_\epsilon N^\epsilon s^{-4}(s/N)^3 .
$$
Use the face estimate up to scale $cs$ and the edge estimate from $Cs$ to $c'N$, or just the face estimate for $s$ comparable with $N$. There are at most $C u N^2s$ such links. For $E_0$ stop the edge estimate at $CH$, giving $C_\epsilon N^\epsilon(H/N)^3$ per link and at most $CN^2H^2$ links. The same bounds hold for $F$ since $D$ stays away from it. Summing yields the two squared Hilbert–Schmidt bounds $C_\epsilon N^{-1+\epsilon}b_s^2$ and $C_\epsilon N^{-1+\epsilon}b_t^2$, taking a smaller $\epsilon$ initially. Their square roots multiply by the trace ideal inequality. The direct term $Q_{ef}$ is exponentially small. This proves (6). $\square$

In the common frames on a box of side $C g$, the part of $A_E^t S_{EF} A_F$ on which at least one end lies within spatial distance $k^{-\gamma/2}N$ of the edge has $L^p$ norm at most $C_p k^{-c}$ for some $c>0$ and every fixed finite $p$. The components in colour can also be paired separately.

Indeed, for a deterministic unit vector $J$ on one class apply the preceding reverse calculation to $J/\sqrt N$. On either time face there are $O(u)$ rows, which cost at most $\sqrt u$ by Cauchy–Schwarz. On a thin class use (2) down to the top mesh $k^{-\beta}g$. On an arbitrary face class stop instead at mesh $g/(\log k)^5$ up to a block ratio. The same proof, with the top tree now of polylogarithmic length, gives $C_p k^{2\sigma C_5}(\log k)^C$ for the normalised reading. Choose $\sigma$ so small that the latter loss is smaller than half the gain on a thin class. Use one common choice of frames for both estimates by starting at this latter mesh for **both**. To see the thin bound with this choice, stop the conditional sum at $k^{-\beta}g$. In the continued construction the sup bound in step 1 and the bounds on the independent integration variables keep the scaled logs there at most a power of $\log k$, which is within the earlier bound. The extra steps use the same comparison in a box of side $C g$ since their total physical collar is $O(g/(\log k)^2)$.

For the class $E_0$ one can use the stronger small-volume bound. For $m$ reverse steps at most $C H^2 M^{2m}$ of its original links can have the same last cell, by the area bound for the smooth surface. In (5) the factor $M^{m/2}$ becomes $C H$. Hence the entire conditional sum for $J/\sqrt N$ is bounded by $C_p k^{2\sigma C_5}(\log k)^C H/\sqrt N$. The same bound holds for the final mean since $\|J\|_1\le CNH$ and $M^{-N_{\rm steps}}\le C(\log k)^5/N$. Even multiplied by $b_0$, the bound is a negative power by $C_5>400$.

Finally take a singular value decomposition of each block in (6). Apply the two moment bounds with exponent $2p$ and Hölder's inequality to each pair of unit vectors, without any independence assumption on the two sides. The two factors $\sqrt N$ cancel $N^{-1}$ in (6). Choose $\epsilon$ small enough to retain a strict power, then sum the logarithmically many classes. The proof is for the two separated patches of the minimum with fixed flat $Q$. To apply it to the mass in `lem-full-mass` requires identification of that reference with this minimum in the chosen frames and control of the terms outside these patches. In particular the estimate does not remove a condition on a partially observed mask.

<a id="lem-reference"></a>**Lower bound sought for the reference.** Let $\bar U_G$ be the reference in
`lem-one-chart`, with the soft average over cells of side $L_0g$. Let $L_1$ be a fixed power of $\log X$ that does not
depend on $L_0$, and $L_0$ a larger power. In units of $g$, for all $\chi$ that are constant on the cells of side $L_0$,
or interpolate between them, and on data as in `lem-full-mass`,
$$
      \bar U_G''(\chi,\chi)\ \ge\ \frac12\Big(\frac{cX}{L_1}\|\nabla\chi\|^2+m_1\|\chi\|^2\Big) .
$$
*Proof.* Let $\alpha=X^{-1/2}L_1$ bound the fields of the sides in local frames. The quadratic reference has the
second derivative of the action, minimised over $v$. Expand it in the fields of the sides, $A=A_0+A_1+A_2+A_3$, where
$A_n$ has $n$ factors. All kernels decay exponentially on the scale $L_1L_0$.
1. *No field.* $A_0$ vanishes on constants. By the soft average $A_0(\chi,\chi)\ge cXL_1^{-1}\|\nabla\chi\|^2$: the weight has
   the strength $X$ per cell of side $L_0$, and the minimum of $X\|\nabla\theta\|^2$ plus this weight is comparable with
   $X\|\nabla\chi\|^2$. The constant does not depend on $L_0$.
2. *One field.* The term to estimate is $X\sum_x\bar b_x\cdot[\chi_x,\nabla\chi_x]$. The following gives the required estimate for averages of local curvature readings on an ordinary reached grid.

   Take $a_j\asymp g/(\log k)^d$ with fixed $d$. In each of $L_0^2$ cells of side $g$ take a linear combination of plaquette logs with coefficient first norm at most $(\log k)^A$ supported in a fixed enlargement, and transport to a common point by paths in the patch of length at most a fixed power of $\log k$. Here $A$ and the enlargement are independent of $L_0$. Denote the average by $\bar b$. For $L_0$ any fixed power of $\log k$ one has, outside a set of probability $O_q(k^{-q})$ for every $q$,
   $$
          |\bar b|\le C_M X_j^{-1/2}(\log k)^{A+2}/L_0 .                     \tag{7}
   $$
   To see this, use the coupling of steps 1 and 2 of [`lem-full-mass`](#lem-full-mass) ending at $a_j$, with the same top mesh $k^b g$. For a single scaled link the noise derivative error has second norm at most $C_M k^{-1/9}(1+n_*)^2$, by the row bound and the geometric sum. Changing either top field costs at most $C_{p,M}(\log k)^C(a_j/(k^bg))^{1-2\sigma}$ in $L^p$. The mean of the zero-start difference vanishes. Thus the error on every specified scaled link is smaller than $k^{-b/3}$ except on a set of probability below every power, by taking a sufficiently high fixed moment. The comparison at the top uses the same tree construction as in (FM). There are only polylogarithmically many links in the patch. Their unscaled logs are $X_j^{-1/2}$ times logarithmic powers on the retained set. Replacing a transported plaquette by its linear curl costs $O(X_j^{-1}(\log k)^C)$, also for the path lengths above. This error after scaling is smaller than any fixed inverse logarithmic power. In the linear law the covariance of the curls has bounded operator norm by the symbol inequality of IV. The squared coefficient norm of the average is at most $C(\log k)^{2A}/L_0^2$ by bounded overlap. The Gaussian tail at $(\log k)^2$ times the standard deviation proves (7). Polynomially many prescribed patches may be treated by a union bound. The resulting exponent $A+2$ does not grow with the power defining $L_0$.

   Applying this to the reference requires deriving the coefficient of the one-difference term as such a curvature average, or estimating its additional terms. Vanishing on a constant rotation alone gives no bound on the coefficients of a first difference. When the representation holds, (7) and Young's inequality give
   $$
         |A_1(\chi,\chi)|\le\tfrac14\,cXL_1^{-1}\|\nabla\chi\|^2+CL_1^{C}L_0^{-2}\|\chi\|^2 .
   $$
   For a large power $L_0$ the last term is at most $\frac1{16}m_1\|\chi\|^2$. **Without the average over $L_0$ it would be
   as large as the mass.**
3. *Two fields.* The terms with both factors from one side contain a gradient of $\chi$, as in 2. They are at most
   $L\|\chi\|\|\nabla\chi\|\le LX^{-1/2}(X\|\nabla\chi\|^2+\|\chi\|^2)$. The others are
   $\sum_x\langle\chi_x,M_x\chi_x\rangle$, up to terms with a gradient. Here $M_x$ denotes the proposed local matrix on $\mathfrak g$. Its entry bound and the comparison of its square sums with (FM) have to hold for the reference being differentiated.
4. *The mass and the held columns.* One can avoid smooth overlapping weights in this step. Tile the array by disjoint squares $W$ of side $D=k^\kappa$ with bounded aspect ratio. First consider a square without pinned values in its double. In a common frame let $a_W$ be the mean of $\chi$. If $\sum_{x\in W}M_x\ge m|W| I$ and $|M_x|\le L$, then
   $$
     \sum_{x\in W}\langle\chi_x,M_x\chi_x\rangle
       \ge \tfrac m2\|\chi\|_W^2-C_m (1+L)^2D^2\|\nabla\chi\|_W^2.
   $$
   Indeed insert $a_W+(\chi-a_W)$, apply Young's inequality to the cross term and use the Poincaré inequality on the square. For transported differences use path transport to one root instead, or include the connection in the error. The bound required of the square sum is one-sided, with no upper bound on its deviations from a scalar other than the entry bound.

   On any square with a pinned crossing in its double no estimate on the sign of the mass is needed. If $h$ is the crossing variation before the soft average, take paths of length at most $CD$ from a pinned site to every site of $W$. Since $h$ is zero at the pin, orthogonal transport and Cauchy–Schwarz give $\|h\|_W^2\le CD^3\|\nabla h\|_{2W}^2$. For the soft variable $\chi$ the cellwise Jensen inequality gives
   $$
       \|\chi\|_W^2\le C D^3\|\nabla h\|_{3W}^2+
                     C L_0^2\|\chi-P h\|_{2W}^2
   $$
   in units of $g$, taking complete averaging cells and $D\gg L_0$. Here $P$ uses the same isometries as the flat averaging penalty. The enlarged squares have bounded overlap. Hence any negative contribution bounded by $L\|\chi\|_W^2$ on these squares is absorbed by a vanishing fraction of the stiffness and soft penalty, since $L(D^3+L_0^2)=o(X/L)$ for any fixed logarithmic loss $L$ and the chosen $\kappa$. This works before minimisation, without comparing the two displaced minima.

   The remaining identification is on squares far from pins. Formula (FM) controls the two-bank minimum when the prescribed data consist of just two finite caps. The local sum of the matrices of the larger constrained problem has not been identified with that minimum to $o(D^2)$ accuracy. In particular this estimate cannot be obtained by restricting a matrix inverse to a square.
5. *More fields.* $A_3$ is at most $X\alpha^3\|\chi\|^2=X^{-1/2}L\|\chi\|^2$ for constants, by (V41), and has a gradient
   otherwise. The logarithm of the determinant is of order one in place of $X$, and is smaller by the same count.
6. *Held columns.* In the same positive quadratic form at the same background, imposing homogeneous constraints on $v$ increases the minimum for fixed $\chi$. The reference Hessian at a new constrained minimum also depends on that minimum. For instance, minimising $\tfrac12(u-t)^2+\tfrac12c(t)u^2$, $c>0$, freely gives $\tfrac12 t^2c(t)/(1+c(t))$, whereas holding $u=1$ gives $\tfrac12(1-t)^2+\tfrac12c(t)$. At zero the second derivatives are $c(0)/(1+c(0))$ and $1+c''(0)/2$. Their order can reverse. Thus the restriction argument applies to the Schur complement of a common Hessian only. For a constrained reference the coefficient estimates in 2 to 5 must hold at its own background. In particular the bound on the average in 2 requires a moment estimate uniform in the prescribed mask. The decay of a two-point function by itself gives only a second moment.

*Rotations away from the identity.* For the finite caps in (FM) one may allow an additional constant angle in a fixed small ball. In the singular coordinates of that proof the matrix $\sum_j c_j u_j\otimes v_j$ has mean $I\,1_{\mathfrak g}$ and entry fluctuations $O_q(K^{3/4}\sqrt I)$ in $L^{2q}$. The comparison in step 2 holds for every entry. Thus the matrix divided by $I$ is uniformly close to the identity with the same exceptional probabilities. The second derivatives of the adjoint action are continuous on the compact group, which gives the claim. For a varying rotation one must control the mixed term in 2 and the change of the constrained integral. The bound on the noise in `lem-one-chart` does not bound the variation of its centres.

<a id="lem-cumulant"></a>**Lemma `lem-cumulant` (comparison of covariances).** This concerns the two inputs of (V66)
in the sphere note. The notation is the one used there. $L$ stands for powers of $\log X$ that may increase, and
distances are in cells. Assume (H), with the first bound $X/L$, for the variables $v$ in one chart and on one product
of balls. Let $f,h$ be functions of $v$ that are local near $x$ and $y$, with $|\partial_if|\le X^{1/2}Le^{-d(i,x)/L}$,
and the same for $h$ and $y$. Then
$$
      \big|\operatorname{Cov}_U(f,h)-\operatorname{Cov}_{U_G}(f,h)\big|\le X^{-1/2}L\,e^{-|x-y|/L} .
$$
*Proof.* Let $U_\tau$ be as in (V65) and $\Delta=U-U_G$. Write $\tilde f=f-\mathbb E_\tau f$. Then
$\frac d{d\tau}\operatorname{Cov}_\tau(f,h)=-\operatorname{Cov}_\tau(\tilde f\tilde h,\Delta)$. On the product $|\tilde f|,|\tilde h|\le L$,
since $|v-v_0|\le X^{-1/2}L$. So $|\partial_k(\tilde f\tilde h)|\le X^{1/2}L(e^{-d(k,x)/L}+e^{-d(k,y)/L})$, and
$|\partial_i\Delta|\le L$ as in (V65). The weighted covariance estimate gives the bound $X^{-1}L\cdot X^{1/2}=X^{-1/2}L$.
It applies, since the set is a product. For the decay write $\Delta=\Delta_1+\Delta_2$, with the local terms nearer to
$x$ and to $y$. Then $\mathbb E_\tau[\tilde f\tilde\Delta_1\tilde h]=\operatorname{Cov}_\tau(\tilde f\tilde\Delta_1,h)$. Terms of
$\Delta_1$ at distances of more than $|x-y|/4$ from $x$ are treated first, as covariances with $\tilde f\tilde h$. The
others have a distance of at least $|x-y|/4$ from $y$. $\square$

*The derivatives of $\bar U$.* Let $\eta a$ and $\eta'b$ be two rotations of $\bar\theta$, with profiles $\eta,\eta'$ and Lie
vectors $a,b$. Pull the integral back to a fixed domain by a change of variables depending on both parameters. In the next formula $U$ denotes the entire transformed action, including the negative log Jacobian and any smooth penalty. Provided the first two derivatives can be taken under this integral, differentiation of its logarithm gives
$$
      \bar U''(\eta a,\eta'b)=\mathbb E_U[\partial_{\eta a}\partial_{\eta'b}U]-\operatorname{Cov}_U(\partial_{\eta a}U,\partial_{\eta'b}U) ,
$$
with the symmetric part of the second derivative. The same holds for $U_G$.
1. *One cell each.* The scores are $X^{1/2}$ times functions as in the lemma. So the covariances differ by at most
   $X\cdot X^{-1/2}Le^{-|x-y|/L}$. The scores of $U$ and $U_G$ differ by a function with a gradient of at most $X^{1/2}L$,
   which costs the same. The means of the second derivatives differ by at most $X^{1/2}L$, by (V65) and (H). This is
   the first half of input 1, for all pairs of colours.
2. *One cell and a constant.* Near $x$ take a profile that is one up to the distance $L^2$. The score of a constant
   rotation of one side has a factor $\alpha=X^{-1/2}L$, and is $L$ times a function as in the lemma. So the sum over $y$
   of the entries is at most $X^{1/2}\cdot L\cdot X^{-1/2}L$. The cut-off region contributes a negligible term. This is
   the second half of input 1.
3. *Two profiles of size $D$.* Per cell the scores are $L(1+X^{1/2}/D)$ times functions as in the lemma, for all colours.
   So the covariances differ per cell by at most $X^{-1/2}L(1+X^{1/2}/D+X/D^2)$, with summable tails. The means of the
   second derivatives satisfy the same bound. For $D=X^{3/8}$ this is $LX^{-1/4}$, which is input 2.

These estimates give (V66) when the rotated factors satisfy the stated score bounds and the two differentiated integrals are justified. The fixed-domain covariance comparison alone supplies neither assertion.

<a id="lem-one-chart"></a>**Proposed chart for (H).** With $V_l$ observed on the sides and in the prescribed columns, the argument requires variables $(\bar\theta,v)$ in which, for given $\bar\theta$, the $v$ integral is over a product of balls and (H) holds with first bound $X/L$.

*Proof.* Here powers of $\log X$ may be lost. So use Core's layers directly, down to the mesh $g(\log X)^{-C}$ in the
tube. The comparison (V69) of fine and coarse layers is not needed.
1. *Gauge fixing.* Use (G1) of [the sphere note](YM4_Sphere_Localisation.md) with the reference fixed during the orbit integration. For each free vertex $z$ project the weighted mean of $P_\gamma(U_0)^{-1}P_\gamma(U)$ onto $G$, using the paths from held vertices in (V51). Outside the tube of unique projection take the first product. Denote the result by $F_z$. For site changes $a$ equal to one at the anchors, $F_z(U^a)=F_z(U)a_z^{-1}$. With $k_X(u)=c_X\exp(-X\|1-u\|^2/2)$ normalised on $G$,
   $$
      \int\prod_z k_X(F_z(U^a))\,\prod_z da_z=1 .
   $$
   This identity holds before any restriction to a chart. It preserves invariant observations. For covariant observations retain the site transformations in the change of variables. At flat data the Hessian of the added action is $X\sum_z|\lambda_z(h)|^2$ in the chord metric. No derivative of a gauge normalisation is required.
2. *Soft averages.* For each cell $y$ of side $L_0g$ insert the probability density $k_X(\bar\theta_y^{-1}\langle\theta\rangle_y)$ in $d\bar\theta_y$, using the chord metric of the quotient for an adjoint rotation. At the flat point this adds $X\sum_y|\delta\bar\theta_y-\langle\delta\theta\rangle_y|^2$ to the Hessian. The average is taken in compatible held frames. This does not change the law
   of the field. By compactness and the quadratic bound on the chord distance near one, the noise exceeds $X^{-1/2}(\log X)^{C_1}$ with probability smaller than every power of $1/k$ for $C_1>1/2$, also after a union bound over polynomially many cells. Dividing its contribution to adjacent differences by $L_0$ gives $O(X^{-1/2}L_0^{-1}(\log X)^{C_1})$ per unit of $g$. The corresponding estimate on the differences of the centres $\langle\theta\rangle_y$ requires separate control of the field. It does not follow from the noise estimate.
3. *The lower bound.* Let $v$ be all $h(b)$. By (V51) and (V52), with the loss of powers of $\log X$ on the fine layers,
   $$
         \sum_b|h(b)|^2\le L\Big(T(h)+\sum_z|\lambda(h)(z)|^2+\sum_x|\theta(x)|^2\Big) ,
   $$
   where $\theta(x)$ is the change of the rotation by $h$. The last sum is at most
   $L\big(T(h)+\sum_y|\langle\theta\rangle_y|^2\big)$, by Poincaré's inequality on the cells of side $L_0g$. So the two
   weights and the action together give $U_{vv}\ge X/L$. The activities change this by at most $X^{1/2}L$, by (V68).
4. *The other bounds.* The action, the two weights and the normalisation are local up to exponential decay, and
   analytic in $v$ and $\bar\theta$. Together with (V68) this gives the second and third bound of (H), and the bounds for
   the scores used in `lem-cumulant`.
5. *The domain of integration.* A product of balls centred at the minimum for each $\bar\theta$ is a moving domain. To use the differentiation formula for $\bar U$ one must either translate the integrand, including the Jacobian and the dependence of the centre on $\bar\theta$, or use a common domain in the rotated coordinates of (V66). Estimates for the omitted probability in the full law alone give neither the Hessian formula on a moving domain nor the bounds for the translated integrand. The uniform chart and the differentiated integral in 3 and 4 remain to be justified.

*The Gaussian part.* In (V66) the lower bound of $\bar U_G''$ uses the minimum of the action for given $\bar\theta$. With
the soft average the minimum is taken over $\theta$ as well. For rotations that vary slowly over $L_0g$ this changes the
stiffness by a factor between two constants. For rotations $\chi$ that vary on the scale $L_0g$ the weight in 2 gives a
stiffness of at least $X/L$. So in step 3 of `lem-start` the constant $c$ before $X|\nabla\chi|^2$ becomes $1/L$. The steps
after it allow this.

*What this rests on.* (V51), (V52), (V67), (V68) and the statements of Core used there.

<a id="lem-factors"></a>**The action of the reached links (`lem-factors`).** Write $a_j$ for the mesh of the straight history, $X_j$ for its strength and $M=L^n$ for the ordinary block ratio. Use the [normalised chord kernel](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1966) and the [density at a reached endpoint](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2209). The average in [Core, Definition `def:average`](../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L1017 "def:average") is deterministic. Its [induction on densities](../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23677 "thm:inductive") concerns $\mathbf RF_{j+1}T\varrho_j$. It gives no identification of that measure with the law of $V_l$. In particular a derivative at the trivial data, as in [`prop:near-derivatives`](../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L8502 "prop:near-derivatives"), would not suffice on the conditional chart.

On a full passing period the negative log of the reached density, up to a constant, is
$$
       X_j\Pi_\Lambda H_w+\Pi_\Lambda P+v_\Lambda .
$$
Indeed the empty coefficient in the failure algebra is one. In a fixed smaller chart at the identity put all auxiliary arguments equal to one. The weak total is independent of them. The classical derivatives of orders one to three have exponentially summable incidence bounds by [the regular input estimates](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2573). For the remaining terms the [incidence norm](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3084), the [contraction of the level sum](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3146) and the finite correction in the density formula give, for $m=1,2,3$,
$$
       \sup_{e_1}\sum_{e_2,\ldots,e_m}
       e^{c_M\operatorname{diam}\{e_1,\ldots,e_m\}}
       \|\partial_{e_1}\cdots\partial_{e_m}(\Pi_\Lambda P+v_\Lambda)\|
             \le C_M .                                                     \tag{F}
$$
Apply Cauchy's formula inside each fixed active chart, before summing. Each support of size $s$ through $e_1$ costs at most $C_M(1+s)^{m-1}$ choices of the other arguments, absorbed by a decrease of the exponent. Take the derivatives after identification of repeated arguments, or count the occurrences separately in that polynomial. The bound includes mixed derivatives in links subsequently held fixed. It also holds in the regular forest chart with the log Haar Jacobian, since that Jacobian is a sum of smooth one-link terms.

In the fixed comparison cube impose the sparsity of `p-sparse` on the whole period and exclude fixed-threshold bad plaquettes within $k^{40}$ meshes of the patch. For patches of polynomial size the loss is smaller than every power of $1/k$, by the one-cell estimate in the proof of `p-sparse`. The [relative coefficient comparison (3)](YM4_Local_RG.md#the-relative-error-for-the-mandatory-coefficient) then has no varying term in the patch. Changes there that keep plaquettes below the auxiliary threshold do not affect the count. Freeze the auxiliary links on the smaller passing chart by the [fold identity](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3137). For a margin $d$ in this chart the difference in log weights, modulo terms independent of the varying links, is at most $C_M k^C e^{-c_M d}+O(e^{-c_M k^{24}})$ for $d\le k^2$. Indeed after a fold the short terms in the variation agree and the long ones are summed from the varied links. Thus (F) applies to the local potential **after** the relative comparison. The variation error in the measures is used before differentiation. No bound on derivatives of a discarded error is needed.

In forest gauge write the fine field as $U_e=\exp(v_e)\Xi_e(V)$ on the nontree links, where $\Xi$ is the stationary lift at the inverse noise map [IV, regular input](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2577). The output is $V$, and $X$ is the input strength. In a product of balls $|v_e|\le u=o(1)$ with $V$ in a sufficiently small identity chart the conditional action $S(v,V)$ is the preceding input action plus the chord cost and the negative log Jacobian. For a whole regular period,
$$
 \begin{split}
   S_{vv}&\ge c_M X I,\qquad
   \sup_e\sum_f e^{c_M d(e,f)} |S_{v_e v_f}|\le C_M X,\\
   |S_{v_e V_f}|&\le C_M(1+Xu)e^{-c_M d(e,f)} .                          \tag{F1}
 \end{split}
$$
Here distances are in output cells. The [principal precision estimate](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2818) gives the first inequality at zero for the classical part. The third derivative bound costs $C_M X u$ in the row sum and (F) costs $C_M$. For the mixed estimate the whole first derivative in $v$ of the classical action with the chord cost vanishes at $v=0$ **for each $V$** by [stationarity](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2809). Differentiate this zero in $V_f$ and integrate the third derivative along $tv$. The derivatives of $\Xi$ and the drift have summable exponential tails by [the local series](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2007). The product of two kernels with these tails has the same bound with a decreased exponent. This proves (F1).

The estimates apply to the full passing density and to the regular local replacements just described. Conditioning on a mask of reached links amounts to restriction at mesh $a_l$ in the original link coordinates. A further integral in which the restriction is expressed through several levels has to retain this constraint and its measure. In particular (F1) is not a proof of (V68) for that integral.

<a id="lem-slow-tail"></a>**Proposition `lem-slow-tail` (what the rate of `lem-tube` gives for the centre).** Let
$d_g(\Psi)$ be the distance of a real vector $\Psi$ from the two-sided vectors with clearance $g$, as in (R) of
[the sphere note](YM4_Sphere_Localisation.md#a-rate-that-replaces-h2). Assume
$$
      d_g(\Psi)\le C_{\Psi,\varepsilon}\,g^{1-\varepsilon}\qquad(0<g<g_0)
$$
for every $\varepsilon>0$ and every $\Psi=e^{-sH}w$, with $s>0$ and $w$ in a set of real vectors with a dense complex
span. Let $f=f^*$ be in the centre of $M_R$ and not scalar. Then $f\Omega\notin\operatorname{Dom}(H^\delta)$ for
**every** $\delta>0$.

*Proof.* As in the proof of (R), the part of $f$ that is odd under time reversal vanishes, since $d_g(\Psi)\to0$ on a
dense set. So let $f$ be even. Put $\xi=(f-\omega(f))\Omega$, and let $\mu$ be its energy measure. Take the function
$\eta$ of that proof, with $\eta(x)=x+O(x^3)$ and $|\eta(x)|\le C\min(|x|,|x|^{-1})$. For a two-sided $u$ with
clearance $g$ one has $\langle\xi,\eta(gH)u\Omega\rangle=0$, by (V3) and since $\eta(gH)\Omega=0$. Hence
$$
      |\langle\xi,\eta(gH)\Psi\rangle|\le\|\eta(gH)\xi\|\;d_g(\Psi) .
$$
The left side is $g\,|\langle\xi,H\Psi\rangle|+O(g^3)$, as $\Psi=e^{-sH}w$. Suppose that $\xi\in\operatorname{Dom}(H^\delta)$
with $0<\delta<1$. Then $\|\eta(gH)\xi\|\le Cg^\delta\|H^\delta\xi\|$. Take $\varepsilon<\delta$ and let $g\to0$. It
follows that $\langle\xi,H\Psi\rangle=0$, that is $\langle He^{-sH}\xi,w\rangle=0$ for all $w$. So $He^{-sH}\xi=0$, and
$\xi$ is a multiple of $\Omega$. Since $\xi\perp\Omega$ it vanishes, and $f$ is scalar. $\square$

*The assumption is not available at present.* In `lem-tube` the square of the error is at most
$k^Ca_k^{2\kappa'(1-\alpha)-2}$, plus the error of recovery, which is at most $l^Ca_l$. The first part is small enough
for $\kappa'$ close to two. For the second part one needs $a_l\le g^{2-2\varepsilon}$. But
[`lem-reached-data`](#lem-reached-data) uses $a_l=k^{-C}g$, and gives only $d_g(\Psi)\le g^{1/2-\varepsilon}$. This is
enough for (H1). For the assumption here one needs finer known data, and then the comparison next to an edge of the
known row, or a better bound for the recovery.

*What is left.* The sharp rate in (R), with its logarithms, can be replaced by the following statement.
* **(S)** If the centre is not trivial, it contains an element $f=f^*$ that is not scalar, with
  $f\Omega\in\operatorname{Dom}(H^\delta)$ for some $\delta>0$.

For a projection with values $0,1$ on the row it says that the probability that its value at the Euclidean time zero
differs from the one at the time $s$ is at most $Cs^{\delta'}$. **(S) is open.** It cannot be tested in the free field,
where the centre is trivial. (WS5) gives only that such probabilities tend to zero, without a rate. By (H2b) of the
sphere note they cannot be as small as $Cs$. So a nontrivial central projection would have to be read at all
scales with errors that tend to zero more slowly than any power of the scale.

*Not needed at present.* With the data of [`lem-reached-data`](#lem-reached-data) nothing is compared below the scale
$g$ next to an edge. So `lem-smooth-order` and `lem-corners` are alternatives only.

<a id="lem-smooth-order"></a>**The order in which the tube is revealed (`lem-smooth-order`).** Use the sets $D_M$ of
(RM1) in [`lem-round-masks`](#lem-round-masks), with the raw layer of `q-recovery` as the complete layer. Number the
sites of the $g$-net on $S$ by $1,\dots,n$, with $n\le Cg^{-2}$. Let the known data at the step $j$ be the records in
$D_{\{1,\dots,j-1\}}$, together with the layer outside the tube. So at **every** step the known set is one of the sets
$D_M$.
1. *Start and end.* For $M=\emptyset$ the known set stays outside $|x|\le g$. So it has the clearance $g$ from $S$, as
   (H1'') requires. For the full $M$ it is the complete layer.
2. *Increments.* Each step adds records within $Cg$ of one site. So the sum in `lem-tube` has at most $Cg^{-2}$ terms,
   with cells of diameter $Cg$.
3. *Shape.* By (RM) the spatial boundary of the known set has reach at least $cg$. In a ball of radius $c'g$ it is one
   graph with a bounded slope. On scales $o(g)$ it is a straight edge, to leading order. So below the scale $g$ only the
   exponents of the flat row and of a straight edge occur, (V26) and (V81).
4. *Scales above $g$.* There the known part of the tube is an arbitrary set of columns. It is used only as known data
   in (2) of the conditional decay, which holds for every observation between the two sides and the full data.

I have checked (RM). For an old sum $m$ and a new bump $a\psi$ the two conditions $m+a\psi=\frac12$ and
$\nabla(m+a\psi)=0$ say that $a$ is a critical value of $(\frac12-m)/\psi$. By Sard's theorem almost every $a$ is
allowed, and compactness makes the margin uniform. So (V82) and [`lem-corners`](#lem-corners) are **not needed** for
(H1). They remain as an alternative. The discrete form of the edge estimate is (Edge1)–(Edge3) of the sphere note.

<a id="lem-corners"></a>**Corners of the known set (`lem-corners`).** The revealed columns form corners. The
decay there is (V82) of the sphere note, and it is used through the comparison (V25). I rechecked both. Write $c$
for the codimension of the corner in space-time and $\delta_0$ for the gain in (V82).

*Two details in (V82).* In the definition of $E(r)$ the points $y$ should run over $|y|\le R/2+2r$. Then the ball
of radius $r$ about a point used for $E(\lambda r)$ stays in the range for $E(r)$, if $\lambda\le\frac12$. The
compactness is as follows. For a fixed shape the difference of two solutions is a solution. Caccioppoli's
inequality bounds its energy by the $L^2$ norm of a potential that vanishes on the known set, and this is compact
by Rellich's theorem. Nearby shapes are mapped to each other by maps close to the identity.

*The comparison (V25) at a corner.* In the units of the mesh let $D_0$ be the size of the box. Near the corner
the field is of the order $|z|^{-s}$ with $s=\frac c2-\delta_0$, by (V82).
1. *The current on the known row.* The known set has the dimension $c-1$ in the directions $z$. So the square sum
   of the normalised current is at most
   $$
         C D_0^{-1}\big(1+D_0^{\,2s-(c-1)}\big)\log D_0\le C D_0^{-2\delta_0'},\qquad
         \delta_0'=\min(\delta_0,\tfrac13) .
   $$
   At a straight edge this is the bound $C\log D_0/D_0$.
2. *The buffer.* The energy within the distance $h_0=D_0^{1/5}$ of the corner is at most $C(h_0/D_0)^{2\delta_0}$.
3. *The reading of the pairing.* In (5) of the conditional decay the local sums cost a factor $D_0^{1/20}$. It
   comes from the separation $D_0^{1/30}$ of the sites. With the separation $D_0^{\sigma}$ the factor is
   $D_0^{3\sigma/2}$. Take $\sigma$ small against $\delta_0'$. Then the error is a negative power of $D_0$.
4. *The choice of the mesh.* These errors have to be below $b^{-2}$. So take $D_0=b^{C/\delta_0'}$ in place of
   $b^{20}$, and then $b$ as a small enough power of $k$.

So at a corner (V25) holds with the relative error $b^{-(4-c)/2-\delta_0+\rho}$.

*Points near several strata.* A cell of side $r_0$ has a distance $s_3$ from a line where two edges meet and a
distance $s_4$ from a vertex. Use (V82) for an edge up to the radius $s_3$, for the line up to $s_4$, and for the
vertex up to $g$. The number of cells in a dyadic class is at most the product of $(s_3/r_0)^2$, $s_4/s_3$ and one.
This cancels against the factors $(r_0/s_3)^{2+2\delta_0}$, $(s_3/s_4)^{1+2\delta_0}$ and $(s_4/g)^{2\delta_0}$.
The product of the remaining factors is $(r_0/g)^{2\delta_0}$, and the sum over the classes costs $C(\log k)^2$.
This is the bound used in `lem-start`.

*Relation to (WS1)–(WS6).* These show what a residual $v>0$ would require: one bit that is read at every wall
around the sphere. The sum in `lem-tube` shows $v=0$, if the exponent is larger than one. It is larger than one
only because the rotation $\theta$ has a mass. In the abelian theory step 3 fails, as it must.

<a id="lem-whole-collar"></a>**Keeping all reached inputs of the observed region.** This
version avoids the fluctuating mean in `lem-pair` completely. Work under the same local
sampler comparison as in `lem-sampler-cut`. The target $I$ is contained in the ball of
radius $r$, $E$ starts at $br$, and $T$ consists of local observations in the annulus.
Take $w\ll u\ll r$. Include among $N$ every reached input of observations with centres
at distance at most $br/2$. Let $Z_T$ be the sampler seeds used by these observations.
Set $R=(V_N,Z_T)$, where $N$ can be enlarged within distance $2br/3$. Take $a$ to be
the remaining reached inputs needed for $I$. Take $O$ to include all reached inputs
at distance at least $br/3$, with $N\cap O$ fixed only once. In particular $O$ contains
the reached inputs of the remaining observations and of $E$.

There are three facts here.

1. The inner observations are fixed by $R$. The other observations and $E$ depend
   only on $O$ and independent seeds, possibly sharing some of $Z_T$. The seeds for
   $I$ outside $Z_T$ occur in none of those observations. Consequently $I$ is drawn by
   a common kernel from $(R,a)$ even given $T,E$. No assertion of conditional independence
   for the raw field given a reached surface is required.
2. Given $(R,T,E,O)$ the law of $a$ is exactly the reached law given $(V_N,V_O)$ in
   the sampler model. To verify this first fix $V_N,V_O$ and all seeds except those
   private to $I$. The observed data in question are then fixed, and the seeds are
   independent of the whole reached field. Disintegrate back. In particular the law has
   no likelihood factor for observations at finer levels left to estimate.
3. Suppose the reached comparison gives a kernel $\nu(V_N)$, the **same** for all $V_O$,
   with integrated excess at tolerance $\delta/32$ at most $d$ for the preceding conditional
   law. The comparison must be for the retained coordinates in a common frame, or on a
   quotient sufficient for the kernel in 1. The reference can use the exact held-field
   mean. It need not be a function of $T$ alone. By convexity the same excess bound
   holds after dropping $O$, and also after dropping $E,O$. If the excess for
   $(R,E\mid T)$ at tolerance $\delta/8$ is $d_R$, it follows that
   $$
       \mathcal E_\delta(I,E\mid T)
            \le C(d_R+d)+O_D(i^{-D}). \tag{AC}
   $$
   Indeed clip the joint law of $R,T,E$ relative to its conditional product at
   $1\pm\delta/8$ and the two bulk kernels relative to $\nu$ at $1\pm\delta/32$.
   The clipped joint laws have density ratio within $\delta$ of one. The variation
   cost for the bulk against the clipped base can be charged before clipping that
   base, by first replacing the bulk and then the base, since the clipped bulk has
   mass at most two. Apply the common kernel in 1 and transfer the joint law back.
   In particular one exceptional set for the original reached law costs its marginal
   probability, with no supremum over exterior values.

By the posterior draw construction, $d_R$ is bounded using a raw cover of $N$ and the
selected seeds, enlarged by $4w$. It is only at this step that the cover is used.
For full-dimensional held portions, include already observed coordinates for free.
The cover should be chosen with the topology required in `lem-centre-record`.

*Count on a flat portion.* For $u=b^{-C_1}r$, covering a row up to radius $br$ costs
$O((br/u)^3)$ cells. If a cell has $C_1-O(1)$ rings with exponent $\kappa_f>3/2$,
(AR) and (AS) apply since $b^{3(C_1+1)-2\kappa_f C_1+O(1)}$ is as small as required
for large fixed $C_1$. A smooth edge costs less area. If the distance to the edge
is comparable with $t u$, $1\le t\le r/u$, a dyadic group has at most
$C(br/u)^2t$ cells, including those within $u$ at $t=1$. Suppose the available rings
up to $tu$ have exponent $\kappa_f$ and those from $tu$ to $r$ exponent $\kappa_e$,
with a bounded number of losses independent of $C_1$. Their total squared tolerance
is bounded by
$$
 C b^{O(1)}(br/u)^2 (r/u)^{-2\kappa_e}
       \sum_{t\ {\rm dyadic}} t^{1-2(\kappa_f-\kappa_e)}.
$$
It tends to zero faster than the required $b^{-2\kappa}$ for sufficiently large $C_1$
if $\kappa_e>1$ and $\kappa_f>3/2$. Both inequalities are strict. This calculation does
not supply those exponents for the truncated observations of an interval. In particular
two separated banks with a narrow opening are different from a single half row.

*What this removes.* For this induction neither `est-near` at given exterior data,
nor a concentration estimate for the mean of the unobserved reached links is needed.
The price is the three-dimensional count. To apply (AC) one still has to prove the
reached comparison in 3 for the full collar geometry, give the estimates through the
transition at the gap and initialise the recursion when there are too few finer meshes.
The unweighted fixed-period comparisons must also have the required uniformity for the
ordered limits.

<a id="lem-reached-joint"></a>**Joint reached-link comparison in (AC).** The bulk term in
(AC) can be treated on a single polynomial-sized graph. In particular, one need not assert
a Gaussian approximation uniform in the values of the held links. The following uses
(4)--(6) of the [Wilson shell calculation](../Archive/04-Wilson-RG/YM4_Wilson_Shell_Decay.md#the-unweighted-comparison-and-colour-cancellation)
with its unselected reached marginal, full colour components and ordinary classical Hessian $Q$.

Take a connected graph $\Gamma$ in a cube of side $D\le b^M$ in reached units, where $M$
is fixed, $b=i^\alpha$ and $\alpha$ is sufficiently small after $M$ and the desired exponent
$J$ are fixed. Work in the index range of the cited identities. Choose any rooted tree.
Use tree coordinates consisting of its link values and the based holonomies on the other
edges. Let $l_j$ be the fundamental cycle currents and $G$ the inverse gauge-fixed quadratic
form of that calculation. Define the reference law by taking a centred real normal vector
of covariance $(l_j,G l_k)$ in the colour coordinates, exponentiating each component
vector after division by $\sqrt{X_i}$, and restoring the tree by independent Haar variables.
Then the joint reached marginal on $\Gamma$ has excess at tolerance $b^{-J}$ relative
to this reference bounded by $C_q i^{-q}$ for every fixed $q$. This is a comparison
of probabilities of all tables on the graph.

*Proof.* Let $Z$ be the actual whitened scaled logs with the smooth clips in the cited
calculation. Choose its auxiliary separation parameter $B=b^P$ with $P$ so large that
$D\le B^\nu$ in that calculation and $C_pD^C B^{-2}\le C_p b^{-J-4}$ in (6).
Decrease $\alpha$ afterwards so (5) gives $i^{-c_0}\le b^{-J-4}$ and the auxiliary
cube fits. All powers in these choices are independent of $q,p$. With $W_j,\zeta$
of (4), integration by parts yields
$$
  \mathbb E[\zeta\partial_j f(Z)]
    =\mathbb E[(\zeta Z_j+\zeta E_j+R_j)f(Z)] .
$$
The event $\zeta\ne1$ and the failures of (5) have probability smaller than every
inverse power. The suprema of the clipped variables and divergences on failure are
polynomial. In particular $|\zeta E+R|\le b^{-J-2}$ outside such an event, by applying
(6) at a sufficiently high fixed moment. The error is in the score, with no derivative
on $f$ on the right.

For an independent standard normal vector $Y$ of the same dimension put
$Z_t=\cos(t) Z+\sin(t)Y$ and $L_t=\cos(t)Y-\sin(t)Z$. For $0\le H\le1$ smooth,
$$
 \frac d{dt}\mathbb E[\zeta H(Z_t)]
       =\mathbb E[H(Z_t)\,Y\cdot(\zeta E+R)].
$$
Indeed use the vector field $\sum_j(Y_j W_j-\zeta Z_j\partial_{Y_j})$ on the product
space. Its derivative on the argument is $\zeta L_t$ and the leading divergences cancel.
Conditionally on the Wilson variables the scalar on the right has standard deviation
$|\zeta E+R|$, independently of the dimension. Truncating its absolute value at
$b^{-J-1}$ therefore costs $O_q(i^{-q})$ by the normal tail and the preceding moment
bounds. The differential inequality is thus
$|u'|\le b^{-J-1}u+O_q(i^{-q})$, $u=\mathbb E[\zeta H(Z_t)]$.
Integrate to $\pi/2$ and remove $\zeta$ at both ends. By approximation of bounded
tables this gives both excess inequalities. Undo the whitening and exponentiate,
paying the negligible probability of clipping. Root-preserving gauge transformations
act freely and transitively on the tree link coordinates at fixed based holonomies.
Their conditional law is precisely product Haar for the Wilson marginal. Restoring
these coordinates is the same kernel on the two laws. $\square$

*Conditional comparison on a connected held graph.* Use only the reached variables
needed by the sampler in (AC), including an outer band covering the inputs of $E$.
Suppose $N$ is connected, and $a$ and $O$ can be enlarged to graphs meeting $N$ but
not each other off $N$. Choose a tree on $N$, extend separately to $N\cup a$ and
$N\cup O$, and take the union. Thus the coordinates of either enlarged graph use
only its own tree variables and the common ones. There are no unobserved relative
frames. A pair of disconnected components of $N$ would not justify this step.

Let $P_N$ be the orthogonal projection onto the span of the held cycles in the
current inner product $(l,G l')$. Write $S_a,S_O$ for the spans of the projections
by $1-P_N$ of the remaining cycles on the two sides, and $P_a,P_O$ for the
corresponding orthogonal projections. In the reference law before exponentiation
the conditional canonical correlations are the singular values of $P_aP_O$.
The conditional means are linear functions of the held logs and the conditional
covariances are the Gram matrices of these projected currents. In particular the
exterior error in (AC) is controlled by the **sum of squares** of these singular
values, with no factor equal to the number of held coordinates.

Here are the precise losses. Put $\sigma=\|P_a P_O\|_{\rm HS}$. If
$\sigma\le b^{-\kappa-\rho}$ for some fixed $\rho>0$, the conditional excess at
tolerance $b^{-\kappa}/32$ is negligible. In whitened conditional coordinates the
joint covariance is identity with off-diagonal blocks of singular values $s_j$.
Diagonalisation gives eigenvalues $1\pm s_j$ in pairs. Under the joint law or its
conditional product, the log ratio has mean bounded by $C\sum s_j^2$ and centred
part a sum of independent multiples of $\xi_j^2-1$ with squared coefficients at most
$C\sum s_j^2$ in total. Its $p$-norm is at most $C_p\sigma$ by expanding even moments.
This proves the excess bound by taking $p$ large. Replacing the held logs by their
exponentials is invertible except on a set of negligible mass by the polynomial
path bounds and the strength lower bound. The remaining exponentials and restoration
of the tree variables on each side are common conditional kernels.

Finally, if the joint law is changed by excess $\eta$ at tolerance $\lambda\ll1$,
clip and normalise it at variation cost $2\eta$. The clipped law is within factors
$1\pm C\lambda$ of the reference and so is its conditional product relative to
the reference conditional product, by integrating the density and dividing by the
common marginal. Returning to the original law costs $O(\eta)$ for both measures.
Taking $J>\kappa$ with slack therefore transfers the assertion to the Wilson law,
using the reached conditional marginal given $V_N$ as reference in (AC).
This calculation identifies the finite-dimensional projection that must be estimated.
An energy estimate on individual directions alone would give only the operator norm.

<a id="lem-disconnected"></a>**Disconnected held links can obstruct (AC).** Distinguish two
statements. For the microscopic Wilson density, if no plaquette meets two different free
groups, the conditional integral factors over those groups at fixed remaining links.
This follows by allocating each plaquette factor to the unique free group it meets.
In contrast, suppose $N$ has two components and there are two paths from $x$ in the first
to $y$ in the second, one in $N\cup a$ and one in $N\cup O$. Assume that the first path
meets the two components just at its endpoints. One can also include initial and final
segments of held links. In the polynomial chart of `lem-reached-joint`, shrinking $\alpha$
if necessary, the law of the full link records and their conditional product given $V_N$
are then asymptotically mutually singular, including for a connected simple group with
trivial centre.

*Proof.* Use notation $A,B$ for the two transports between the same endpoints. In the
joint law $d(A,B)=o(i^{-1/16})$ in probability for a bi-invariant distance. Indeed the
closed loop has a filling in the ambient cube using polynomially many plaquettes, by
coordinate paths. The product distance is at most the sum of the plaquette distances
by conjugation invariance. Use `lem-single` and $X_i\ge c i^{1/4}$, taking the graph
power small. This claim does not require the filling to lie in the observed graph.

For nontrivial centre the relative centre change of the two components fixes $V_N$
and changes $A$ by an arbitrary central factor. Under the conditional product one
already loses at least $1-1/|Z(G)|$ of the agreement probability. Here is a stronger
bound not using the centre. Transfer the joint law to the reference in `lem-reached-joint`
at $o(1)$ variation cost. This also transfers the conditional product at $o(1)$ cost.
Choose a tree extending separate trees on $N$ and containing the first connecting path,
rooted at $x$. In tree coordinates write
$$
       V_{uv}=g_u^{-1}L_{uv}g_v,\qquad g_x=1,
$$
with $L=1$ on the tree and $L_{uv}$ exponentiated cycle coordinates otherwise.
The other vertex variables are independent Haar and $A=g_y$. For $h$ near identity
multiply each $g_v$ in the second component by $h$ on the left and apply
$\operatorname{Ad}h$ to the unexponentiated cycles for the non-tree edges of that
component only. This fixes every held link, while $A$ goes to $hA$.

This change costs $o(1)$ in variation uniformly for $d(h,1)\le i^{-1/32}$.
In fact for the covariance $C$ of the unscaled cycle vector, $\|C^{-1}\|\le C_0$
by the non-tree coefficients and the lower bound for $G$. Both dimension and $\|C\|$
are bounded by a fixed power of the graph diameter by the kernel bound and tree lengths.
For the block rotation $D_h$, the entropy relative to the original normal law is
$\tfrac12\operatorname{Tr}(C^{-1}(D_h C D_h^*-C))$ by determinant invariance.
It is bounded by a polynomial in the diameter times $d(h,1)$, hence tends to zero
on decreasing $\alpha$. Use the variation bound by the square root of twice the
entropy and contract under exponentiation. The Haar coordinates cost nothing.

Apply this change on the $A$ side of the conditional product only. Its variation cost
is at most the cost just obtained since the other kernel depends only on $V_N$.
Average $h$ over the ball of radius $i^{-1/32}$. For fixed $A,B$ the fraction giving
$d(hA,B)\le i^{-1/16}$ is $O(i^{-\dim(G)/32})$ by Haar volume in a coordinate chart.
Thus under the conditional product $d(A,B)\le i^{-1/16}$ has probability tending to
zero, whereas in the joint law it tends to one. $\square$

*Which projections retain the obstruction.* The argument works with the transports
in $G/Z(G)$ as well. The ball-volume argument is unchanged, since the centre is
finite and the quotient is locally isometric. Suppose the two components run between
an inner and an outer cut. Take the first transport along the inner cut and the second
along a held path to the outer cut, a path on that cut, and a held path back.
Both quotient transports are determined by the respective cut and the common quotient
links. If the two held components are simply connected, replacing $V_N$ by $C(N)$
does not change the conditional product of these quotient transports. The different
lifts differ by site centre changes, under which both quotient transports are invariant.
Thus on the bare polynomial chart of `lem-bare-rings` the one-interval comparison
itself fails in this two-component geometry even for $C(N)$. This is a statement
about cuts that each join the two components. It does not cover two free regions
separated by fixed links, or the ordered-limit prediction of a distant packet.

<a id="lem-hs"></a>**From directional decay to the sum of squares on a flat portion.**
Here is a dimension-independent step for `lem-reached-joint`. Use the cover in mesh units.
Suppose there is room in a fixed-ratio annulus of radius $S$ between the inner and outer
records, with $S$ at least a small fixed power of $i$. Suppose that there the held links
are those of a coordinate row, possibly thickened to $|t|\le H\le c S$, or the part of
this layer over $x_1\ge0$, with $c$ sufficiently small. The shapes need only hold on
the annulus, with fixed margins. The following bounds are uniform in the inner and outer
ranks. In this paragraph the space at a record $D$ is the span of all cycles on $D\cup N$
orthogonally to the held cycles. Write $P_D$ for its orthogonal projection.

*One intervening region.* For $u,v$ unit currents in the respective inner and outer spaces,
set $A_u=Gu$, $A_v=Gv$. Thus $QA_u=u$ and $\|\nabla A_u\|_2+\|A_u\|_4\le C$ by the
symbol estimates and four-dimensional lattice Sobolev. On $N$ both potentials are exact,
since their periods against the held cycles vanish. Write $A_u=d\phi_u$ there.
Choose a scalar cutoff $\chi$ equal to one inside and zero outside, changing in this
annulus, with differences of orders one and two bounded by $C/S,C/S^2$.
On oriented positive links use the value of $\chi$ at the tail. Put
$B_u=\chi A_u+\phi_u({\rm head})d\chi$, extending $\phi_u$ in the transition region.
Then $B_u$ is exact on $N$ by the product rule, agrees with $A_u$ on the inner record
and vanishes on the outer record. In particular
$$
  (u,Gv)=(u,B_v)-(v,B_u)
    =(A_u,[Q,\chi]A_v)+(u,\phi_v({\rm head})d\chi)-(v,\phi_u({\rm head})d\chi).
$$
For the first equality use the representations of $u,v$ as cycles on their respective
enlargements by $N$, with the inner or outer part separated from the transition. More
explicitly $A_v-B_v$ is exact on the inner enlargement: its primitive on $N$ is
$(1-\chi)\phi_v$, zero where the inner record meets $N$. The primitive of $B_u$
on $N$ is zero where the outer record meets $N$.

For an integer $1\le n\le S$ impose on each current the vanishing of the averages of
its potential on cubes of side comparable to $S/n$ tiling a fixed enlargement of the
transition. One may take an entire cube about the origin here. These are $O(n^4)$
linear conditions. By Poincaré the local norm $\|A_u\|_2$ is at most $CS/n$.
On either bounding plane $t=\pm H$ the local second norm of $A_u$ is at most
$C(S/n)^{1/2}$ by applying the one-dimensional trace inequality over $S/n$ sites.
Extend the primitive on the held layer constantly in the $t$ direction past these
two faces, reflecting in $x_1=0$ for a half row. This is needed only in a collar of
the support of $d\chi$. For a radial cutoff use this extension near the equator and
cut it off for $|t|\ge c' S$, with $c'\gg c$ small enough that the projected equatorial
annulus is still in the prescribed region. Choose a common additive constant by
subtracting the average on this connected equatorial patch. Indeed the extension
before the cutoff has gradient of norm at most
$C(S/n+\sqrt S\sqrt{S/n})\le CS/\sqrt n$ there, by the trace bound and the bound
on the layer. Poincaré in the product of the spatial annulus or half annulus with the
time interval costs $CS$, uniformly by scaling (or a finite overlapping box cover).
This absorbs differentiation of the extra cutoff. Hence
$\|d(\phi_u({\rm head})d\chi)\|_2\le C/\sqrt n$ by the discrete product rule.
Pairing with $v$ costs at most this times a constant by the upper form bound.

The commutator has second norm in the enlarged transition at most
$C S^{-1}\|\nabla A_v\|_2+C S^{-2}\|A_v\|_{2,{\rm loc}}+C e^{-c'S}$.
Indeed expand $Q(x,y)(\chi(y)-\chi(x))A_v(y)$, subtract $A_v(x)$ from the last
factor and use the vanishing first moments of $Q$ on the remaining factor.
The tail and the pairing off the enlarged transition are exponentially small by
the exponential rows and the global fourth norms. Thus the displayed bilinear form
is $O(n^{-1/2})$ on the two subspaces. Removing the two finite-rank restrictions
gives $s_j(P_{\rm in}P_{\rm out})\le C j^{-1/8}$ by the approximation-number
characterisation. At the last mesh sizes one may impose the individual site values
in the enlarged transition instead, giving exponentially small remainder after
$O(S^4)$ conditions. The total ranks are polynomial in $i$.

*Several intervening regions.* Insert projections on full bands of thickness comparable
with $S$ in disjoint subannuli, leaving equally large spaces between successive bands.
For a band $D$ between $A$ and $B$,
$$
       \|P_A(1-P_D)P_B\|\le i^C e^{-cS}.
$$
Indeed the two residual currents $(1-P_D)u,(1-P_D)v$ are supported on their old graphs
enlarged by $D$, and their potentials are exact on $N\cup D$. Subtract gradients extending
these primitives so that the potentials vanish on $N\cup D$. Extensions by zero beyond
the vertices suffice, since path summation bounds these corrections polynomially in
the graph size. They leave $QA$ and all cycle pairings unchanged. Use the same commutator
identity with the cutoff crossing the middle of $D$. Both corrected potentials vanish
throughout the band, so only exponentially long interactions contribute. This argument
does not require a finite-range Hessian.

Inserting four bands gives five successive factors up to negligible operator and
Hilbert-Schmidt errors. Each satisfies the preceding singular-value bound. By
$s_{j+k-1}(UV)\le s_j(U)s_k(V)$ the product has singular values at most $Cj^{-5/8}$
up to negligible errors, hence bounded Hilbert-Schmidt norm. A further band before
these five gaps therefore permits the entire directional decay from the inner record
to that band to be retained in Hilbert-Schmidt norm, by the ideal inequality. Only
a fixed ratio of radii has been used. This argument requires the stated flat geometry
in the chosen annulus. In particular the extension by reflection for a single edge
does not extend a primitive across a slit with two different traces.

<a id="lem-flat-transfer"></a>**Directional estimate for the full flat row.** Here is the
passage from the classical symbol to the projection estimate in the simplest geometry.
Assume that throughout the intervening region the held set consists exactly of a flat
row of thickness $H=o(r)$, with an arbitrary truncation inside radius $r$. Use the
symbol assumptions in the shell calculation, in particular the uniform leading
Maxwell form and exponential rows. In this geometry the exponent in `lem-reached-joint`
can be taken arbitrarily close to two. The following argument allows a hole at the
inner cut. It does not require a pointwise curvature bound on a whole fine boundary.

*One fixed ratio.* Use a large fixed number $L_0$. Take an inner band of radius $s$
and an outer one of radius $L_0 s$, with thicknesses at most a tenth of their radii.
As $s\to\infty$, $r/s\to0$, the norm of the product of their two projections is at
most $C L_0^{-2}+o(1)$ with $C$ independent of $L_0$. To see this choose an outer
unit current $v$ as in `lem-hs`. In units of $s$, the potentials $A_s=sGv$ are
bounded in homogeneous $H^1$ and in $L^4$, with mesh $1/s$. Pass to a subsequence,
weakly in first differences and strongly in local $L^2$, by piecewise affine
interpolation. Traces on compact pieces of the row also converge strongly in $L^2$,
by the discrete normal trace inequality applied to the difference from smooth
approximations. Moving the plane by $H/s$ costs $O(\sqrt{H/s})$ by the normal
difference bound.

Write $A$ for the limit and $F=dA$. In the ball of radius $L_0/2$ one has
$d^*F=0$ off the row by applying $QA_s$ to smooth functions there and passing to
the limit by the symbol estimate. The tangential trace of $A$ is a gradient on the
row outside the origin by exactness on the held graph. It is a gradient through the
origin as well. Indeed test its curl with a cutoff at distance $\epsilon$ from the
origin. The $L^2$ norm of the cutoff derivative on the row is $O(\epsilon^{1/2})$.
Thus $F$ has vanishing tangential trace on each side. Reflect $F$ with tangential
components odd and normal components even. This yields a closed and coclosed form
on each reflected ball: the tangential jumps vanish by the trace condition and
the normal jumps cancel by the choice of parity. Hence
$\sup_{B_5}|F|\le C L_0^{-2}$ by the interior mean value estimate and the uniform
second norm. The bounds are separate on the two sides.

*No loss of energy at the small hole.* Take a smooth cutoff $\chi$ equal to one
on radius two and zero past radius four. Form $B_s(\chi)$ as in `lem-hs` with the
scaled difference and a primitive $\phi_s$ on the held set. On the support of the
cutoff differences extend $\phi_s$ so that it converges strongly in $H^1$ to
$$
 \Phi(x,t)=\phi(x)+\int_0^t A_t(x,z)\,dz,\qquad d_x\phi=A_x(x,0).
$$
For detail, on a slightly wider equatorial annulus fix the additive constant by
the average at time zero. The primitives at the two faces converge strongly in
tangential $H^1$ to $\phi$ by the trace convergence and Poincaré. Their difference
in value from the primitive at zero tends to zero by vertical integration.
Extend constantly beyond each face and use a fixed cutoff away from the equator.
Inside the thin layer the gradients equal $A_s$, whose second norm there tends
to zero by the fourth norm bound. This gives strong convergence to one extension
of the trace. The difference from $\Phi$ has zero trace and can be approximated
in $H^1$ on a smaller annulus by smooth functions vanishing near the row. For example
cut off near zero using the one-dimensional Hardy inequality on each side and
then smooth. Add their lattice restrictions by a diagonal choice. This changes
no held values where $d\chi$ is supported.

In scaled energy notation $\langle A_s,Q_s B_s(\chi^2)\rangle=0$ since the latter
potential $B_s(\chi^2)$ is exact on the held graph and zero on the outer band.
Consequently
$$
 \lim_s\langle B_s(\chi),Q_s B_s(\chi)\rangle
     =c_Q\int |d\chi\wedge(A-d\Phi)|^2 .
$$
Here $Q_s$ is the rescaled Hessian and $c_Q$ its leading Maxwell coefficient,
passing to a subsequence if needed. To verify this identity subtract the zero
pairing before taking the limit. The terms with two bare potentials combine to
$-\frac12\sum_{x,y} A_s(x) Q_s(x,y) A_s(y)(\chi(x)-\chi(y))^2$
with the scaled counting measure and contractions understood. Strong local second
norm convergence suffices by the exponential second moments and Taylor expansion
of $\chi$. All other pairings have at least one factor $\phi_s d\chi$ or
$\phi_s d(\chi^2)$ strongly converging in first differences. The form bound permits
smooth approximation in that factor and the symbol estimate gives the continuum
pairing against the other weakly convergent factor. Thus the limit is the difference
of the two Maxwell pairings. Expanding $d(\chi A+\Phi d\chi)$ gives the displayed
square exactly. This cancellation is why no convergence of the energy inside the
shrinking hole has been assumed.

The normal component of $A-d\Phi$ vanishes and its tangential components are
vertical integrals of $F_{tx}$. The square is therefore $O(L_0^{-4})$. Every unit
inner current pairs the same with $A_s$ and $B_s(\chi)$ by the primitive argument
of `lem-hs`, in scaled duality. Cauchy-Schwarz proves the claimed norm bound,
uniformly by the subsequence argument.

*Iteration.* For any $\kappa<\kappa'<2$ choose $L_0$ so the one-step norm is
at most $L_0^{-\kappa'}$ once $s/r$ and $s$ exceed fixed constants. Such constants
exist by the preceding sequential assertion. Starting beyond this fixed loss, insert
bands at successive ratios $L_0$ as in `lem-hs`, leaving a final fixed-ratio annulus
for its Hilbert-Schmidt estimate. The sum of the exponential remainders remains
negligible, since all ranks are polynomial and $r$ is at least a small power of $i$
in mesh units. Thus the final Hilbert-Schmidt bound is $O(b^{-\kappa'})$.
This proves the bulk input of (AC) for the stated flat connected geometry on the
Wilson chart. It uses the reached law comparison, not an identification of the
continuum law with its linearisation.

<a id="lem-edge-transfer"></a>**A single straight edge.** For the half-row version of the
same annulus, with centre on the edge, the bulk comparison holds with some exponent
strictly greater than one. This needs no sharp expansion in slit eigenfunctions.

Here are details of the continuum estimate used in the compactness argument. Put
$K=\{t=0,x_1\ge0\}$, and write $y\in\mathbb R^2$ for the other two coordinates.
Consider $F=dA$ on a cube with tangential trace zero on $K$ and $d^*F=0$ off $K$.
Assume $A\in H^1$ locally, with gradient tangential trace on $K$. The latter
property extends through an omitted point on the edge by the same trace argument as
for the full row. On smaller concentric cubes:

* There exists a potential $B\in H^1$ with $dB=F$, zero tangential trace on $K$,
  and $\|\nabla B\|_2+s^{-1}\|B\|_2\le C\|F\|_{2,{\rm larger}}$ at scale $s$.
  To obtain the initial potential, reflect the closed form in the cube faces by
  pullback to a doubled torus. The tangential traces agree distributionally
  across the reflections, and every coefficient is odd in at least one coordinate,
  hence has mean zero. Fourier inversion by $d^*\Delta^{-1}$ gives the bound.
  The tangential trace of this potential on the half plane is a gradient (potentials
  differ by gradients on the cube). At unit scale its primitive with constant
  subtracted has bounded $H^{3/2}$ norm by the trace bound on the gradient and
  Poincaré. Extend across the edge by the linear combination of the two reflections
  at speeds one and two with coefficients $3,-2$, matching value and first derivative.
  This extension is bounded on $H^1,H^2$, hence on $H^{3/2}$ by interpolation.
  Cut off with room and lift the trace to $H^2$ in the ambient cube by the trace
  right inverse. Subtract the gradient of this lift and rescale.
* Stationarity $\int F\cdot dW=0$ holds for compactly supported $H^1$ potentials
  with zero tangential trace there. First remove the edge by the logarithmic cutoff
  in the transverse plane, with Dirichlet integral tending to zero. Componentwise
  truncation permits this for unbounded potentials. Away from the edge use the
  tangential trace condition to cut off next to the plate. The normal derivative
  of this cutoff multiplies only tangential components in $dW$, so the error tends
  to zero by the one-dimensional Hardy bound. The remaining variations are supported
  away from $K$.
* For bounded energy the forms are precompact in local $L^2$. Select the potentials
  above and pass to a subsequence Cauchy in local $L^2$. For their differences
  $B'$ use $W=\chi^2 B'$ in the difference of the stationarity equations. This gives
  $\|\chi dB'\|_2\le2\||d\chi|B'\|_2$. In particular the forms are Cauchy.
  Also all fixed derivatives parallel to the edge are bounded in second norm on
  smaller cubes. Apply this same inequality to a difference quotient of $B$ in
  $y$, whose second norm is bounded by its first derivative bound. Pass to the
  limit, using weak compactness of the potentials furnished by the first step for
  the new forms. The trace condition and stationarity persist. Iterate.

Normalise the larger energy to one. Precompactness gives uniform absolute continuity
in the transverse disc of radius $\theta$, first with $y$ integrated on a fixed
smaller square. The uniform derivative bounds in $y$ upgrade this to uniformity in
$y$ by interpolation and Hilbert-valued Sobolev embedding in two dimensions
(restrict the $L^2$ target to the transverse disc). Integrating over a $y$ square
of side $2\theta$ proves
$$
           \sup_F\int_{B_\theta}|F|^2=o(\theta^2).
$$

In the discrete cutoff argument of `lem-flat-transfer` use the same constant
extension from the faces on the half row and reflect across its straight edge.
The limiting primitive on the equatorial patch is required only on the half row.
In place of the axial potential choose $d\Phi=A-B$ on a cube containing the cutoff,
using the first step above. The difference between extensions has zero trace on
$K$ and can be approximated in $H^1$ away from $K$ by the edge cutoff and Hardy
argument for scalars. The limiting square is at most $C\|F\|_{L^2(B_{C'})}^2$
for fixed $C'$, hence $o(L_0^{-2})$ after scaling the larger cube to unit size.
Choose $L_0$ large enough to give a norm strictly less than $L_0^{-1}$.
The iteration with `lem-hs` gives a fixed positive margin in the exponent. The
proof uses one straight edge, with no second bank approaching it.

<a id="lem-bare-rings"></a>**Initial intervals on the bare lattice.** For the flat and
single straight edge geometries the comparison extends to a microscopic inner radius
between $K^\eta$ and $K^{M\alpha}$ in bare mesh units, where $\eta>0$ is fixed smaller
than $M\alpha$, $M$ fixed and $\alpha$ sufficiently small. Here the ratio is $b=K^\alpha$,
the data in the interval are $C(N)$, $N$ is the full or half row truncated at the two
cuts, and the layer thickness is $o(r)$ in those units. Take the complete product
subcomplex of the spatial annulus or half annulus and the time interval, including its
boundary. The two endpoint bands are disjoint. This is an initial interval statement,
not a claim about all possible prefixes.

In `lem-reached-joint` take the original plaquette law at $i=K$. Only the local
identities (4)--(6) there are used, not the transfer from bare data to a coarser grid.
On this mesh $Q=d_1^*d_1$ on cycles by [IV 1787,1874](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1787).
The derivative comparison with the ordinary action is immediate by Taylor expansion
on the tree chart: there are polynomially many plaquettes, and the error per scaled
derivative is at most $C X_K^{-1/2}$ times the square of the maximal scaled link
logarithm on that chart. A tree of coordinate paths gives a bound by the area of a
coordinate filling times the maximal scaled plaquette logarithm. The latter is a
logarithmic power off negligible probability by the short-cube proof of `lem-single`
with no averaging steps. Thus the same small powers used in (5) suffice. The
free-current construction, cutoff derivative, Haar derivative and the moment argument
for (6) use just this local score estimate and the Fourier kernel bounds. There is no
margin to be allocated to reverse steps here. The analysis cube with radius $K^{1/400}$
has no winding. In particular the restriction on the number of remaining RG steps in
the raw-to-reached comparison is not needed for this use of the integration identities.

First hold $U_N$ in full. The annular and half-annular products are simply connected,
and the two enlarged endpoint graphs meet this connected held set. Apply the joint
comparison and `lem-flat-transfer` or `lem-edge-transfer` directly. To pass to $C(N)$,
condition on a representative lift and then perform independent Haar centre rotations
at the vertices of $N$. This is the exact original conditional law by `lem-centre-record`.
The two endpoints involve disjoint vertices, so the randomisation is a product kernel
and carries the conditional product to the new conditional product. The excess cannot
increase. Thus in these geometries the two tails of `est-R` are smaller than every
fixed inverse power at any strictly smaller exponent. This use of independent vertex
rotations differs from trying to recover a transport between two components.

In the same bare window the unconditioned estimate required for the bounded sublist
in (AR) only needs an upper comparison by twice the product plus negligible mass.
It follows by the same projection proof with no held set. In `lem-hs` omit the primitive,
and in the compactness argument the limiting curvature is harmonic through the whole
ball. For the cutoff primitive use an ordinary potential of this harmonic curvature,
bounded on the unit cube by $C L_0^{-2}$ by radial integration, and subtract it from
$A$ to obtain $d\Phi$. For disjoint inner and outer graphs use separate trees joined
by a single path in the ambient cube. The connector's tree variables are independent
Haar, so separate restoration is valid after marginalising the connector. Alternatively
rotate the two subgraphs independently at their roots, which contracts excess against
their invariant product. For full inner and outer regions project first to their
boundaries by the bare plaquette factorisation.

<a id="lem-front"></a>**The front of the revealed part (`lem-front`).** In a flat chart let the
opening be $|x|<\min(g,\Lambda z_+)$, where $x$ is normal to the sphere within the row,
$z$ is normal to the front along the sphere, and $y$ runs along the front. Consider first
radii for which the cap $g$ is inactive. Write $q=(t,x,z)$ for the transverse variables and
$$
 K_\Lambda=\{t=0,\ z\le |x|/\Lambda\}.
$$
Use the same set in three dimensions and its product with the $y$ axis in four. The free
curvature is closed, coclosed off the held set and has zero tangential trace there. The earlier
claim that the exponent approaches two as $\Lambda$ decreases is false. For all sufficiently
small fixed $\Lambda>0$ the sharp exponent in the centred energy estimate is instead
$$
 \int_{B_r^4}|F|^2\le C_\Lambda(r/R)^{2+2\lambda_\Lambda}
                \int_{B_R^4}|F|^2,\qquad
 \lambda_\Lambda(1+\lambda_\Lambda)=\mu_\Lambda,\qquad
 \mu_\Lambda\asymp(1+|\log\Lambda|)^{-1}.
$$
Here $\mu_\Lambda$ is the first nonzero Neumann eigenvalue of the unit two-sphere cut
along $K_\Lambda$. The two lips of the cut have separate traces. All arguments apply
componentwise in the Lie algebra.

*Angular estimate.* The form domain consists of $H^1$ functions on two hemispheres whose
traces agree across an open arc of length $2\arctan\Lambda$. Compactness follows from
compactness on each hemisphere and the kernel consists of common constants. For the upper
bound take opposite constants on the two hemispheres, reducing them to zero near the open
arc by the logarithmic cutoff from radius $2\Lambda$ to a small fixed radius about its centre.
The squared norm stays bounded below and the energy is $O(1/|\log\Lambda|)$.

Conversely on either hemisphere the squared difference of the mean and the trace average
on this arc is at most $C(1+|\log\Lambda|)$ times the Dirichlet integral. Subtract the
hemisphere mean, use Poincaré and the trace bound to $H^{1/2}$ on the circle, and note
that the squared $H^{-1/2}$ norm of a normalised arc of length $a$ is bounded by
$C\sum_{n\ge0}(1+n)^{-1}\min(1,((1+n)a)^{-2})$. The arc average is common. A second
application of Poincaré gives the claimed lower bound. With Dirichlet values on the cut,
the lowest eigenvalue is bounded below uniformly, since a fixed arc has zero trace.

*Along the front.* Normalise $R=1$ and the energy to one. All fixed $y$ derivatives of
$F$ have bounded local second norm. To see this put
$W_h=h^{-1}\int_0^h i_{\partial_y}F(q,y+s)\,ds$. Its exterior derivative is the difference
quotient $F_h$ of $F$, and its tangential trace on the held set vanishes. Stationarity
of $F_h$ with the variation $\chi^2 W_h$ gives
$\|\chi F_h\|_2\le2\||d\chi|W_h\|_2$. This variation is admissible even with only the
potential and its exterior derivative in $L^2$. Indeed translate the argument a small
distance in the negative $z$ direction and smooth tangentially on a sufficiently smaller
radius. The tangential trace now vanishes on a relative neighbourhood of the held set
in the plane. At fixed tangential smoothing, the normal derivatives of tangential
components are in $L^2$ by the exterior derivative identity. Cut off next to the plate
using the normal Hardy inequality there, localising the cutoff in that neighbourhood.
The normal derivative of the cutoff multiplies only tangential components. Pass back
by continuity of translations and convolution. This also proves the trace assertion
for $W_h$ by taking tangential traces before the integration in $y$, in distributions.
Pass to the limit and iterate. In particular $F$ and $\partial_y F$ have uniformly
bounded transverse second norms for $|y|$ small, by one-dimensional Sobolev embedding.

*Transverse problem.* For almost every such $y$, put $E=i_{\partial_y}F$ and
$B=*_3(F|_{dy=0})$, two one-forms in the $q$ variables. The field $E$ is divergence
free off the cut, with tangential trace zero, and $B$ is divergence free with zero
normal flux on each lip. For the latter assertion use closedness of $F$ and the
tangential trace condition. The weak flux equation against scalar functions with
different traces on the lips follows first away from the edge and then by truncation
and a logarithmic cutoff at the edge rays. The three-dimensional curls of $E$ and
$B$ are bounded in second norm by that of $\partial_y F$, by the two first-order
equations. For $E$ the curl identity holds across the cut as well.

On a transverse ball of radius $s$ each of these one-forms $V$ differs from a
gradient by a field of norm at most $Cs\|dV\|_2$. Use the radial primitive of $D=dV$,
$$
             C(q)=\int_0^1 \tau\, i_q D(\tau q)\,d\tau .
$$
Minkowski gives the bound by $s\int_0^1\tau^{-1/2}d\tau$. The homotopy identity
$dC=D$ follows first with lower limit $\epsilon$, then by the $L^2$ bound
$\|\epsilon^2 D(\epsilon\,\cdot)\|_2\le\epsilon^{1/2}\|D\|_2$. This argument in
distributions works on the cut cone since dilations preserve it. For $E$, $C$ has
zero tangential trace on the cut. Indeed $D$ is a $y$ derivative of the transverse
part of $F$, with zero tangential trace. For positive lower limit the trace of
the radial integral is the integral of the traces, by tangency of the radial vector
and continuity of pullback and trace on compact subpatches of the open faces.
Pass to the limit in the graph norm of $d$.

For $E$ take $V-C=du$ on the whole ball, with the constant chosen so $u=0$ on the
connected cut. For $B$ take this primitive on the cut ball. Its angular section is
simply connected (the complement of a closed arc), and the primitive belongs to
$H^1$ after subtracting a constant by Poincaré on the two half balls and matching
on the opening. Replace $u$ by the harmonic function $v$ with the same spherical
values and respectively zero Dirichlet or natural Neumann condition on the cut.
For $E$ the equation against scalars vanishing on the cut follows by the same
translation and cutoff argument as above. For $B$ use the weak flux equation.
Pairing against $u-v$ gives $\|d(u-v)\|_2\le\|C\|_2$.

Expand $v$ in the angular eigenbasis. The radial coefficients solve
$(r^2 v_j')'=\mu_j v_j$, so finite energy leaves only the powers $r^{\lambda_j}$
with $\lambda_j(1+\lambda_j)=\mu_j$ and $\lambda_j\ge0$. The constant contributes
no energy. Hence the norm of $dv$ contracts by at most
$\theta^{1/2+\lambda_\Lambda}$ on passing from $s$ to $\theta s$.
For fixed sufficiently small $\Lambda$, $\lambda_\Lambda<1/2$. Writing $m(s)$
for the transverse second norm of $V$ gives
$$
             m(s/2)\le 2^{-1/2-\lambda_\Lambda}m(s)+Cs .
$$
Iteration gives $m(s)\le C_\Lambda s^{1/2+\lambda_\Lambda}$ uniformly in $y$.
Integrating its square over $|y|<s$ proves the estimate.

*Sharpness.* For a first nonconstant Neumann eigenfunction $Y$ put
$v(q)=|q|^{\lambda_\Lambda}Y(q/|q|)$ and $F=*_3 dv$ independent of $y$, with no
$dy$ components. The zero flux condition makes $F$ closed across the cut, its
tangential trace is zero and it is coclosed off the cut. It is an admissible
curvature: the radial primitive is $i_qF/(1+\lambda_\Lambda)$ and has zero
tangential trace. Stationarity follows by the admissible-variation argument above
and gives minimality for its boundary data by convexity. Its four-dimensional
energy scales exactly as $s^{2+2\lambda_\Lambda}$. Small trace jumps in a narrowing
opening therefore do not justify the energy convergence used in the earlier
comparison with the full row.

*Scope.* The strict gain over exponent one holds for a fixed conical opening.
At points a distance $d$ ahead of its tip, the two edges are separated on radii
below $c\Lambda d$, and the cone estimate applies on radii above $Cd$ while the
cap is inactive. The fixed ratio between these regimes may depend on $\Lambda$.
There is no uniform gain here when the width is capped and the radius grows
compared with the cap.

<a id="lem-cone-transfer"></a>**Transfer at a fixed opening.** The fixed-angle estimate
in `lem-front` gives the bulk comparison of `lem-reached-joint` at each exponent strictly
less than $1+\lambda_\Lambda$ in the following geometry. In the intervening annulus the
held layer is the product of a time interval of thickness $o(r)$ with all lattice cubes
under the spatial graph $z\le |x|/\Lambda$, rounded in the $z$ direction. The centre
is on the line of tips. Bounded mesh changes in the heights are harmless if the set
remains a subgraph. The fixed ratio estimates below also apply to subgraphs whose
rescaled heights converge locally uniformly to this graph with a common Lipschitz bound
in lattice units. The held graph must be connected as in `lem-reached-joint`.

*Extending a primitive.* The two uses of flatness in `lem-hs` and `lem-flat-transfer`
are the extension in the equatorial annulus and the decay of the limiting curvature.
Here is a lattice extension argument for the first. Work in a slightly enlarged equatorial
annulus away from the tip point at the origin. Cover the intersection with the graph
boundary by finitely many boxes in which a vertical reflection and the paths below
remain in this enlargement. The graph bound $L$ is fixed, so the boxes can have side
$c(L)s$ on a band of radius $s$. Include interior boxes and take an overlapping cover
of the connected held portion with overlaps on the held side of volume comparable
to $s^3$. This is possible for the limiting cone by compactness and paths in its
interior, hence also for all sufficiently close subgraphs. For a column of integer
height $m(x,y)$ reflect a value at $z>m$ to $2m-z$. Horizontal neighbours of the
reflected points can be joined by first descending to the smaller height, moving
horizontally and then ascending. Each path has length bounded in terms of $L$ and
each edge belongs to boundedly many paths: the column pair is incident to the edge
and the original height is determined within $O_L(1)$ by its reflected height.
The map is bounded on values and first differences in second norm, including when
only one endpoint is above the graph. The same proof uses the top vertex heights
of the subcomplex, lowering by a bounded number of steps to an available horizontal
edge when necessary.

In each box Poincaré for the extension bounds the primitive modulo a constant.
Comparing the constants on the held overlaps gives one constant on the whole patch.
A partition of unity on the boxes has gradient $O_L(1/s)$, absorbed by this Poincaré
bound. Extend past the time faces as in `lem-hs`. This gives exactly the bounds of
that proof with constants depending on the fixed slope, including the Hilbert-Schmidt
summation. No estimate across a shrinking slit was used.

For the limiting cutoff pairing a strongly converging extension is needed. Simple
reflection of a varying staircase need not converge strongly in first differences.
Instead, on the scaled central slice first take a weak $H^1$ limit of the extensions
with the common constant fixed. On the held interior its gradient is the tangential
trace of $A$ by strong trace convergence in `lem-flat-transfer`. The same holds on
the two time faces, whose primitives differ in norm from the central one by $o(1)$.
For any smooth approximation to this limiting extension, subtract its restriction
from the discrete primitive **before** reflecting. On the held slice the limsup
of the second norm of the difference and its first differences is bounded by the
$H^1$ approximation error there. Indeed the scaled gradients are exactly the
strongly convergent traces on occupied edges, the values converge by Rellich,
and the boundary of the limiting graph has zero volume. In particular edges in
the vanishing boundary neighbourhood contribute $o(1)$ by uniform integrability.
For the time layer use the fourth norm bound for $A_s$ and the same trace estimates
uniformly between the two faces. Reflect the residual with the bounded extension
operator, add back the smooth approximation on the whole patch, and take a diagonal
sequence. This gives the required strong extension while keeping the discrete
values exact.

*Limiting field.* For an outer current the limiting potential $A$ has exact trace on
the held interior by the preceding argument on compact subsets, including on both
sides of the line of tips. Removal of the origin does not change exactness: the
spatial subgraph is a Lipschitz half space locally and its punctured conical part
is simply connected. The trace belongs to $H^{1/2}$ on the whole plane. The weak
equation off the held set follows by testing the symbol away from it, so `lem-front`
gives $\|F\|_{L^2(B_C)}\le C_{\Lambda,C}L_0^{-1-\lambda_\Lambda}$ in the fixed-ratio
argument.

To choose the cutoff primitive, take an ordinary potential $A^0$ on a larger cube
with $H^1$ norm bounded by a constant times the curvature norm there, by the reflected
Fourier construction of `lem-edge-transfer`. Its trace on the held portion is a
gradient, since $A-A^0$ is a gradient on the cube. Take the scalar primitive of that
trace, subtract the mean, and extend it by the spatial graph reflection and constantly
in time on the smaller cube. Its $H^1$ norm is bounded by $C_\Lambda\|A^0\|_{H^1}$
by the trace inequality and Poincaré. Add the result to a primitive of $A-A^0$ to
obtain $\Phi$. Then $\|A-d\Phi\|_2\le C_\Lambda\|F\|_{2,{\rm larger}}$ and $\Phi$
has the required trace. The difference from the extension already constructed can be
approximated in $H^1$ by functions vanishing near the held set: translate towards
negative $z$, smooth tangentially and use the normal Hardy cutoff as in `lem-front`.
The cutoff square in `lem-flat-transfer` now bounds the one-step norm by
$C_\Lambda L_0^{-1-\lambda_\Lambda}+o(1)$. Iteration and `lem-hs` prove the assertion.

*Counting positions.* On an annulus where the opening remains conical the row, the
two faces of its spatial boundary and the tip line have dimensions three, two and one.
For a cell of size $u$, write $d_1$ for distance to the faces, $d_2$ for distance
to the tip line, both truncated to $[u,r]$. A dyadic class has at most
$C_\Lambda b^C(r/u)(d_2/u)(d_1/u)$ cells in an $O(br)$ box on a bounded number of
layers of cells along the graph. This follows by projecting onto the line, the face
and the normal in turn. Provided the intervening rings see these three geometries
up to a bounded number of losses, the squared tolerances sum to at most a fixed
power of $b$ times
$$
  C_\Lambda \sum_{d_1,d_2}
    (d_1/u)^{3-2\kappa_f}
    (d_2/d_1)^{2-2\kappa_e}
    (r/d_2)^{1-2\kappa_c}.
$$
The flat exponent $\kappa_f>3/2$, the single-edge exponent $\kappa_e>1$ and the
cone exponent $\kappa_c>1$ all leave strict room. This count is for a fixed
geometry. It does not count the successive positions of a moving tip as a single
line.

<a id="lem-cap-transfer"></a>**A resolved opening of constant width ending at a straight front.**
There is a second limit in the projection argument. Here is the calculation for a rectangular
opening on the reached lattice. Write $p=(y,z)$ along the opening and $(x,t)$ transverse to it.
In the intervening region take as held set the product of $|t|\le H$ with
$$
                   \{\,z\le0\ \text{or}\ |x|\ge g\,\}.
$$
Take the centre on $x=t=z=0$. Both sides are joined behind the front. Lengths in this
statement are in mesh units. Suppose $1\ll g\ll r$, $H=o(g)$, with all the scale
separations by fixed powers and with the polynomial chart restrictions of
`lem-reached-joint`. In this case the bulk comparison in (AC) holds with every exponent
**below one**. The change in exponent comes from a boundary term in the energy, derived
below. This statement concerns the bulk comparison, not the cost of revealing the
record in (AC).

*Compactness and the difference of primitives.* As in `lem-flat-transfer` work between
bands of radii $s,L_0s$, with $s/r\to\infty$, and let $v$ be a unit projected outer current.
Use units of $s$ and write $h=1/s$, $e=g/s$, $a=H/s$, $L=\log(1/e)$. Pass to a subsequence
of $A_s=sGv$ as there. On the held layer $A_s=d_h\phi_s$, with $d_h$ the scaled difference.
Use multilinear interpolation of scalar values. For the component of a one-form in
direction $j$, use constant interpolation in direction $j$ on each cell and multilinear
interpolation in the other directions. Thus the gradient identity is exact inside the
held cells. This interpolation differs in second norm by $O(h)$ from full multilinear
interpolation by the first difference bound. In directions transverse to $j$ its weak
first derivatives have bounded second norm.

On a fixed $p$ annulus $\mathcal P$ away from zero and inside the outer band define
$$
 J_s(u,p)=\phi_s(u,0,p)-\phi_s(-u,0,p),\qquad
 j_s(p)=L^{-1/2}\int_{2e}^{d} J_s(u,p)\,\frac{du}{u},
$$
where the first two arguments are $x,t$ and $d>0$ is a small fixed radius fitting
the comparison. Slight margin changes in $\mathcal P$ are understood. The following
estimate has no logarithmic loss:
$$
 \int_{\mathcal P}\int_{2e}^d |\nabla_p J_s(u,p)|^2\,\frac{du}{u}\,dp
       \le C\|\nabla_h A_s\|_2^2 .
$$
Indeed the derivative is the difference of the tangential components of $A_s$ at
the two ends of a semicircle. Apply Cauchy-Schwarz on that semicircle and integrate
in radius. For $z<0$ the difference of the primitives itself is the line integral
of $A_{s,x}$, so on a fixed negative sector its second norm at $u$ is $O(\sqrt u)$
by the trace bound. Poincaré from this sector gives the same integral bound for
$J_s$ on $\mathcal P$, with a constant depending on the annulus. Thus $j_s$ converges
on a subsequence weakly in $H^1$ and strongly in $L^2$ to $j$, zero on $z<0$.
Changing $d$ by fixed factors does not change this limit. Also
$$
 \left\|\sqrt L\, J_s(2e,\cdot)-j_s\right\|_{L^2(\mathcal P)}=o(1).
$$
For this use $\|J_s(u)-J_s(2e)\|_2\le C\sqrt u$ by integration within the two held
parts, then integrate in $du/u$ and divide by $\sqrt L$. The missing fixed length
in the logarithmic interval costs $o(1)$. The angular derivative estimate on
exhausting annuli gives $\|\nabla j\|_2\le C$ on the punctured $p$ disc of radius
$L_0/4$, with $C$ independent of $L_0$. Angular Poincaré using the negative half
gives $\int |j|^2/|p|^2\le C\int|\nabla j|^2$, hence extension through zero by cutoff.

In particular the *unscaled* jump vanishes. The limiting primitives on the two parts
of the row agree along $x=0$. To see this, normalise on the negative sector and use
the tangential trace bound, Poincaré on each side and the preceding $O(\sqrt u)$
estimate to take their traces at $x=0$. They glue to an $H^1$ primitive on the full
row through the annulus. The origin is removed as in `lem-flat-transfer`. Thus the
ordinary limiting curvature obeys the full-row bound $C L_0^{-2}$ on a fixed inner
cube. This says nothing yet about $j$.

*Equation for the rescaled jump.* In the transverse plane take the angular function
$\Theta=1-|\arg(x+it)|/\pi$ on $-\pi\le\arg\le\pi$. Use a smoothed version $\Theta_s$
equal to one on $x\ge e, |t|\le a$, zero on $x\le-e, |t|\le a$, with
$|\nabla\Theta_s|\le C/(e+|(x,t)|)$. For example replace $|t|$ in the upper half-plane
angle by a smooth nonnegative function zero through $a$, equal to $|t|$ past $2a+2h$
with bounded derivative, and blend to a smooth step in $x/e$ on radii below $e$.
For estimating second differences one may use the larger smoothing width
$\ell=\sqrt{e(a+h)}$ instead of $a+h$. On a fixed transverse disc these choices give
$$
 \|\nabla\Theta_s-1_{\{|(x,t)|>2e\}}\nabla\Theta\|_2=O(1),\qquad
 \|\nabla^2\Theta_s\|_2\le C/\ell .
$$
Indeed the inner transition costs bounded energy, and on radius $u>2e$ the changed
angular fraction is $O(\ell/u)$. The same estimates hold for scaled lattice
differences by summing over cells with $h\ll\ell\ll e$.

Take smooth $f(p)$ supported inside the positive half disc, and a smooth transverse
cutoff $\eta$ equal to one near zero and zero beyond $d$. The link field
$\Theta_s d_h(f\eta)$, using the tail value of the multiplier, is an allowed variation.
It is exact on the held set, with primitive $f\eta$ on the positive $x$ part and zero
on the other, since the support stays away from the join. Thus it pairs to zero
with $Q_s A_s$. Divide the variation by $\sqrt L$. The pairing may be computed with
the leading Maxwell symbol up to $o(1)$. In fact for a compactly supported variation
$W$ the error is bounded by
$C h\|\nabla_h A_s\|_2\|\nabla_h^2 W\|_2$
by the cubic remainder of the symbol and Plancherel. Replacing the mesh curl pairing
by its interpolated integral has the same bound: shift each neighbouring value in
the interpolation sum onto the smooth factor and use the first difference of its
curl. For these variations the bound tends to zero since $h/\ell\to0$.
This argument also applies to products with fixed smooth functions below.

Only the transverse angular derivative times $\nabla_p f$ remains to leading order.
The part containing $\partial_p A_{s,\perp}$ integrates to $o(1)$ by moving the
$p$ derivative to $f$, since $\|\nabla\Theta_s\|_{4/3}$ is bounded locally and
$\|A_s\|_4\le C$. Integrating the angular derivative of $A_{s,p}$ on each semicircle
gives the same endpoint difference on both, with the factor $1/\pi$. Consequently
$$
                     \frac{2}{\pi}\int \nabla j\cdot\nabla f=0.
$$
The trace of $j$ is zero on $z=0$. Odd reflection and the two-dimensional interior
estimate give $\sup_{B_5}|\nabla j|\le C/L_0$ on the positive side and hence
$\sup_{B_5}|j|\le C/L_0$.

*The cutoff square.* The extension in `lem-flat-transfer` needs a correction in
this geometry. In the equatorial patch extend the two primitives separately, from
$$
  D_\pm=\{\pm x\ge e\}\ \cup\ \{\pm x\ge-e,\ z\le0\}
$$
times the held time interval. The two values agree on their overlap. The staircase
of each part is a uniformly Lipschitz graph in diagonal coordinates in the $x,z$
plane. For clarity, take lattice columns in direction $(1,-1)$ for $D_+$, indexed by
$x+z$ and $y$. In each column the set is a ray and the first occupied heights of
neighbouring columns differ by a bounded number of steps by monotonicity in $x,-z$.
Join neighbouring reflected points by bounded paths, moving first in the increasing
$x$ and decreasing $z$ directions, which stay inside. This gives the extension bound
of `lem-cone-transfer` in a unimodular lattice basis, and likewise for $D_-$.
Use the strong residual construction there to get extensions $P_s^\pm$ converging
strongly in $H^1$ to the **same** $\Phi$ of `lem-flat-transfer`. In detail the limiting
central trace is the full-row primitive just obtained. Approximate it on the whole
spatial patch by smooth functions before extending each residual. Correct both
time extensions to $\Phi$ by the same smooth variations vanishing near the plane.
All these constructions are needed only near the support of $d\chi$.

Take $P_s=P_s^-+\Theta_s(P_s^+-P_s^-)$ there. It is exact as an extension of the
held primitive, including behind the front. In the gradient of this expression
only $(P_s^+-P_s^-)\nabla_h\Theta_s$ can fail to converge strongly. The following
are useful details of the estimate on a fixed transverse disc within this patch.
The constant time extension of the faces in the construction has uniformly bounded
spatial first derivatives in second norm at each time, by the uniform trace bound.
It differs in second norm on $p$ slices at $x=2e$ from the central primitive by
$o(1/\sqrt L)$: the change in the spatial second norm is $O(\sqrt{a+h})$ by normal
integration, and the one-dimensional trace inequality in $x$ gives
$O((a+h)^{1/4})$. This estimate applies on the occupied side using intervals of
fixed length there. The identical assertion holds at $-2e$. The bounded extensions
in $x$ and the same trace estimate then give, for $\rho=|(x,t)|$ small,
$$
 \|(P_s^+-P_s^-)(x,t,\cdot)-J_s(2e,\cdot)\|_{L^2(\mathcal P)}
       \le C\sqrt{\rho+e}+C(a+h)^{1/4}.
$$
Here the estimate refers to the constant extensions before adding the common
time correction, which cancels in the difference. It follows by integrating the
spatial gradients from the two indicated faces at fixed $t$. A cutoff away from
the equator adds only strongly converging terms. The same estimates apply to the
neighbouring values in the product rule. Squaring and integrating against
$C\rho\,d\rho/(\rho+e)^2$ up to a small radius $\beta$ gives
$C\beta+o(1)$. Outside that radius use strong convergence, then let $\beta$
decrease to zero. Together with strong convergence of $\sqrt L J_s(2e)$ this yields
$$
 \nabla_h P_s=\nabla\Phi+
        \frac{j(p)}{\sqrt L}\nabla_h\Theta_s+o_{L^2}(1)
$$
in the sense of interpolated gradients on the transition, using only the part of
the jump term near the equator. With a nonsmooth $j$ this denotes the limit with
a smooth approximation in the $p$ variables, taken last. Its error is bounded
by a constant times the second norm of the approximation error, uniformly in $s$.
The angular gradients divided by $\sqrt L$ tend weakly to zero and their squared
measures tend to $(2/\pi)\delta_{(x,t)=0}$, by direct integration on the two
semicircles.

Use $P_s$ in $B_s(\chi)$ and $B_s(\chi^2)$ of `lem-flat-transfer`. The difference
of pairings there now tends to
$$
 c_Q\int |d\chi\wedge(A-d\Phi)|^2
    +\frac{2c_Q}{\pi}\int |j(p)|^2\,|d_p\chi(0,0,p)|^2\,dp ,
$$
for a radial cutoff. To verify passage through the nonlocal Hessian, first work with
smooth approximations to $\Phi$ and $j$. The extra first differences can be represented
by those of $\Theta_s j/\sqrt L$ with a fixed transverse cutoff, since derivatives
on the smooth factors have vanishing norm. Their mesh second difference penalty
is $O(h/\ell)$ as above. The upper form bound controls the remaining approximations.
For the cross terms containing $A_s$, the two pairings with $d_hP_s$ cancel to leading
order by $d(\chi^2)=2\chi d\chi$. Explicitly the remaining product contains
$d\chi\wedge A_s$ paired against $dP_s\wedge d\chi$ and passes by strong local
second norm convergence of $A_s$. The two bare-potential terms use the same double
commutator as in `lem-flat-transfer`. The square of the correction contributes the
displayed measure because the cutoff derivative on the plane is tangential.
Thus no product of two merely weak limits is taken. The result is $O(L_0^{-2})$.
The directional norm for one fixed ratio is at most $C/L_0+o(1)$.

*Summation over the modes.* For the Hilbert-Schmidt step of `lem-hs` one can take the
extra linear constraints to be the vanishing cell averages in the $p$ variables of
$L^{-1/2}\int_{2e}^d J_s(u,p)\,du/u$, on a mesh of spacing $1/n$ in a fixed
enlarged $p$ annulus. These are $O(n^2)$ constraints and control its second norm
by $C/n$. For completeness the errors here must be quantitative. With the
potential averages of `lem-hs` set to zero, the spatial gradients of the separate
face extensions have second norm at most $C/\sqrt n$ at each time in scaled units.
Fix the common constant on the joined part. The same estimate holds for their
values by Poincaré and reflection. Accordingly the difference from $J_s(2e)$
in the preceding estimate is bounded by
$C\sqrt{(\rho+e)/n}+C(a+h)^{1/4}$, and the comparison of $\sqrt L J_s(2e)$ to
the logarithmic average costs $C/\sqrt{nL}$. Thus the gradient of the blended
extension has norm at most
$$
           C n^{-1/2}+C\sqrt L\,(a+h)^{1/4}.
$$
The second term tends to zero by a fixed power in the polynomial regime. For
$n$ up to a small fixed power of $i$ the same singular value estimate as in
`lem-hs` follows. For larger singular value indices retain this last power bound
by monotonicity. Insert a fixed number of additional separated bands so that the
product of these powers beats the square root of the polynomial rank. The finite
number of bands may depend on the fixed separation powers. The exponential
remainders are still negligible. This proves bounded Hilbert-Schmidt norm across
a fixed-ratio outer annulus, so the iteration of `lem-flat-transfer` gives every
exponent below one as claimed.

The distinction from an uncapped opening is the extra square. Estimating only the
ordinary limiting curvature would miss it. If a family of order $(r/u)^2$ cells
must all be revealed at such a front, this exponent alone does not suffice for
(AS).

<a id="lem-cap-rank"></a>**The exceptional part of the signed Wilson comparison.**
In the setting of `lem-cap-transfer`, order the canonical correlations
$s_1\ge s_2\ge\cdots$ for one real colour component. For each fixed positive integer
$m$ and every $\epsilon>0$ the estimate is
$$
               \left(\sum_{j\ge m}s_j^2\right)^{1/2}
                    \le C_{m,\epsilon}\, b^{-2+1/m+\epsilon}.       \tag{CR}
$$
The same list occurs in each colour since the quadratic form at zero is colour
scalar. In particular, after keeping one spatial mode the exponent is arbitrarily
close to $3/2$, and after keeping two it is arbitrarily close to $5/3$.

*One band.* Impose on the outer current in `lem-cap-transfer` just the scalar
linear condition
$$
                       \int_{2<|p|<4,\ z>0} z j_s(p)\,dp=0 .
$$
It is independent of the additive constant in the primitive. In the compactness
limit the same condition holds on $j$. The odd reflection is harmonic on the full
disc. Its degree-one term is a multiple of $z$, and orthogonality on circles gives
that this multiple vanishes. Interior derivative bounds from the bounded Dirichlet
integral now give $\sup_{B_5}|j|\le C L_0^{-2}$ on the positive side. For example
apply the interior gradient estimate to each derivative on the reflected disc
and use Taylor's formula at the origin. In the cutoff square both terms are now
$O(L_0^{-4})$. Thus for the transfer $P$ across a single fixed ratio, in one
colour,
$$
           s_1(P)\le C/L_0+o(1),\qquad s_2(P)\le C/L_0^2+o(1).
$$
This is a codimension-one restriction on the input. No assumption about which
singular vectors coincide across scales is required.

*Iteration.* The norm of the $m$th exterior power of a map is the product of
its first $m$ singular values. Thus on one step it is at most
$C^m L_0^{-(2m-1)}+o(1)$ for fixed $m,L_0$. Multiply these norms on the successive
bands, choosing $L_0$ sufficiently large after $m,\epsilon$. The replacement by
the product of projections has negligible error also on the exterior power, by
telescoping the tensor power of contractions. Up to the start of the final
fixed-ratio annulus this gives $s_m^m\le C b^{-(2m-1)+m\epsilon}$, using monotonicity
of the singular values. Remove the first $m-1$ singular terms of this partial
product, then multiply the remainder by the final Hilbert-Schmidt factor of
`lem-cap-transfer`. The removed part still has rank at most $m-1$. The best rank
approximation in Hilbert-Schmidt norm proves (CR).

*The Wilson law.* Write $P$ for the joint reached law of $(V_N,a,O)$ and
$P^\times$ for its own conditional product given $V_N$. On the tree of
`lem-reached-joint`, take the whitened conditional residual coordinates of the
two families of based cycle logs, in their respective singular bases. Denote the
first ones by $X=X(V_N,a)$ and $Y=Y(V_N,O)$, each with values in the Lie algebra.
Use a common root in $N$, so the scalar product is invariant under its rotation.
Set the coordinates to zero outside the log chart and use equivariant radial clips
at $b^\nu$ for sufficiently small $\nu>0$. There is a signed comparison
$$
 P=(1+s_1\langle X,Y\rangle+R)\,P^\times+\mathcal R,\qquad
 |R|\le b^{-3/2+\epsilon},\qquad \|\mathcal R\|_1\le C_q i^{-q}
 \quad\text{for every fixed }q.                                  \tag{CW}
$$
This is an assertion on the joint law, with all held values integrated. Using
the first two spatial modes gives the sum of the two corresponding bilinear
terms and the bound $b^{-5/3+\epsilon}$ instead.

To prove this, first use the reference conditional normal vectors. For a single
scalar pair the log likelihood against its conditional product is
$$
  -\tfrac12\log(1-s^2)
    +\frac{sXY}{1-s^2}
    -\frac{s^2(X^2+Y^2)}{2(1-s^2)} .
$$
For either law the sum of the terms of order at least two has $p$-norm at most
$C_p\sum s_j^2$ by the triangle inequality, with the colour multiplicity included
in the constant. The sum of omitted linear terms has mean at most the same bound
and centred $p$-norm at most $C_p(\sum_{\rm omitted}s_j^2)^{1/2}$. Indeed the
pairs are independent in canonical coordinates and each centred product has
bounded moments. Use (CR) with smaller slack and an arbitrarily high fixed
moment. The stated bound on the remainder follows outside negligible mass under
both laws, also after exponentiation since the square of the leading sum is
$O(b^{-2+o(1)})$ with any fixed small power loss. The probability of clipping
the retained coordinates is negligible. Transfer through the tree reconstruction
on the common log chart. Finally use the clipped comparison of `lem-reached-joint`
with $J>3$. On the clipped laws both the joint and its own conditional product
change by relative $O(b^{-J})$. Returning to the original laws costs negligible
variation even after multiplication by the clipped coordinates. This proves (CW)
rather than just a statement about the quadratic form.

*Passage through the sampler.* The leading term in (CW) has a precise meaning
for the conditional comparison with $R_0=(V_N,Z_T)$ of (AC). Here take the outer
record $O$ large enough to generate the outer observations and $E$. Given $V_N$
the kernels producing $(R_0,T,E)$ use only $O$ and independent seeds. The
remaining kernel for $I$ uses $a,R_0$ and private seeds. Under the reference
$P^\times$ of (CW) put
$$
 X_I=\mathbb E^\times[X\mid I,R_0],\qquad
 Y_E=\mathbb E^\times[Y\mid R_0,T,E],\qquad
 Y_0=\mathbb E^\times[Y\mid R_0,T].
$$
Then the signed difference between the sampled joint law of $(I,R_0,T,E)$ and
the law making $I,E$ independent given $(R_0,T)$ has leading density
$$
                s_1\langle X_I, Y_E-Y_0\rangle                  \tag{CJ}
$$
against the sampled $P^\times$, with the same remainder bounds up to constants.
Indeed the marginal of $(R_0,T,E)$ is identical for $P$ and $P^\times$ before any
approximation, since their $(V_N,O)$ marginals agree. Conditional on $(R_0,T,E)$
in the product model, the generating variables for $I$ and for the outer record
are independent. Projection of (CW) first gives the term with $Y_E$. Integrating
over $E$ at fixed $(R_0,T)$ and adjoining $E$ again gives the term with $Y_0$.
Both operations contract variation and preserve the pointwise bound on the
projected remainder. Transfer to the coupled history at the averaged sampler
cost. The formula is for the bulk step with $R_0$ retained. It does not assert
that the signed term disappears upon dropping $R_0$ or bound the cost of
revealing $R_0$ itself.

<a id="lem-cap-endpoints"></a>**Removing the auxiliary record in the signed term.**
In (CJ) the rank of a mixture over $R_0$ cannot be inferred from the ranks before
mixing. In the resolved geometry one can instead localise the two singular currents
before using the spatial reconstruction. Here are the losses in this argument.

Use the rectangular setting of `lem-cap-transfer`, with $N$ truncated outside the
inner cut and extended to a fixed fraction of $br$ as in (AC). Use the complete
connected part behind the front, so the truncations of $N$ by intermediate inner
and outer bands are connected. Choose the input graphs $a,O$ to allow their
cycles modulo $N$ to be represented in fixed enlargements of their respective end
regions, using the held links there. For cubical product annuli this follows by
joining the contact vertices inside the held part of the end band: from each side
one can travel to negative $z$ in the spatial band and cross there. Equivalently,
one may take the entire inner cube and outer shell with their overlaps with $N$.
Assume $T$ contains the microscopic centre records on a simply connected spatial
strip behind the front joining the two end bands, with room for the spatial
reconstruction at level $i$.

Use the cell bounds (AS) for the cover in (AC) with tolerance $b^{-5/4}$.
Use them also for the shorter interval with inner radius $C b^{1/3}r$ and outer
radius $c b^{2/3}r$, with tolerance $b^{-1/3}$. Keep $T$ unchanged. The second
application can use the raw inner and outer regions including the end observations,
since all the remaining observations are in the intervening region and are
assigned as in (AC). In both applications require negligible integrated excess.
These are uses of the smaller intervals in the induction. They have not been
proved for every prefix. Under these inputs the original joint law $P_*$ of
$(I,T,E)$ satisfies, for each sufficiently small $\epsilon>0$,
$$
 P_*=(1+s_1\langle U(I,T),V(E,T)\rangle+R_*)P_*^\times+\mathcal R_*,
 \qquad |R_*|\le b^{-5/4+\epsilon},\quad
 \|\mathcal R_*\|_1\le C_q i^{-q}.                                  \tag{CE}
$$
Here $P_*^\times$ uses the two original conditional marginals. $U,V$ are
conditionally centred given $T$ and take values in one copy of the Lie algebra.
They can be taken bounded by $2b^\nu$ with $\nu>0$ arbitrarily small. All
exponents refer to the ratio $b$ of the original interval. For the shorter
interval the geometry and the polynomial hierarchy in `lem-cap-transfer` must
still hold.

*Localising the singular currents.* Work first in the real current space for one
colour. Write the inner unit singular current as $u=(1-P_N)l$ where $l$ uses only
inner cycles with returns in the held end band. Truncate $N$ at distance $b^{1/3}r$
to $N_1$ and put $u_1=(1-P_{N_1})l$. Then
$$
 \|u_1-u\|=\|(P_N-P_{N_1})u_1\|
               \le C_\eta b^{-1/3+\eta}\|u_1\| .
$$
Indeed the range of $P_N-P_{N_1}$ is an outer space in the comparison with $N_1$
held: the links of $N$ missing from $N_1$ are all beyond its outer cut. Enlarge
the outer record to overlap $N_1$ by a fixed factor. Apply `lem-cap-transfer`,
using only the operator norm. Since the difference is orthogonal to $u$, $\|u_1\|$
is bounded, regardless of the norm of $l$. The outer singular current has the
same estimate on truncating the held graph from within at $b^{2/3}r$. This time
the omitted held cycles belong to the inner enlargement, and one uses the
adjoint projection estimate. Neither truncation asks for inversion of a small
singular value.

In the reference chart a current difference of this norm has $p$-norm at most
$C_{p,\eta}b^{-1/3+\eta}$ as a linear reading. Use the same tree on each end for
the full and truncated calculations. The two end trees extending the local held
trees can be joined by a held path and extended to the entire held tree.
The local cycle logs are conjugated to the common root along the tree path.
Differences of their based linear combinations therefore have the preceding
estimate outside the negligible wrapping event. If a different held path is
used for transport, the change is bounded by the branch norms times a polynomial
in the diameter times the largest plaquette distance, by a filling in the ambient
cube. This loss can be made $o(b^{-2})$ off negligible mass by decreasing the
chart exponent. The joint comparison of `lem-reached-joint` transfers the tail
bounds to the Wilson law. Thus after a small exponent loss one can replace the
two clipped readings by local ones at distance $O(b^{-1/3+2\eta})$, except on
a set of negligible probability. Radial clipping is a contraction.

*The colour frame.* Choose the two local roots on the observed strip behind
the front. Use (1) of the [spatial reconstruction](../Archive/06-Spatial-reconstruction/YM4_Spatial_Proxy.md)
along a path in that strip. At the two ends retain its comparison gauges,
which are functions of the local histories and auxiliary variables. On the path
itself use the reconstructed transport, computed from the strip data. The
distance between the resulting transport and the true one is at most the sum
of the link discrepancies by bi-invariance. Its $p$-norm is bounded by a fixed
power of the diameter times $C_p i^{\delta_1/10}X_i^{-1/2}$, with $\delta_1$
the small reconstruction exponent. Hence it is at most $b^{-2}$ outside
negligible probability for a sufficiently small chart exponent.

If only $C(D)$ on the strip is given, choose a measurable lift. The true
microscopic input there differs by centre-valued site changes. Adjust the
initial uniform frames on the right to cancel these changes before using the
reconstruction. Conditionally on the original history the adjusted frames are
still independent Haar. In the endpoint calculations the adjustments are
determined locally up to a constant centre element on each connected patch.
Constant centre changes cancel in the adjoint action of the comparison gauges,
by the nested path formula in the spatial reconstruction. Consequently the two
end readings can be put in one frame using local histories at each end, $T$
and auxiliary uniforms. The uniforms attached to the **chosen lift** can be
fixed at each cutoff by taking a realisation with exceptional probability no
larger than twice the average. Use a common choice for both readings. This
does not fix the true forward seeds. It avoids taking a mixture of ranks over
an additional shared frame variable.

*Removing $R_0$.* For a bounded table $H=H(I,T,E)$ use double centring
$$
 H^\circ=H-P_*^\times[H\mid I,T]-P_*^\times[H\mid E,T]+P_*^\times[H\mid T].
$$
Then $(P_*-P_*^\times)H=P_* H^\circ$. In particular $P_*^\times |H^\circ|
\le4P_*^\times|H|$. To keep track of signed errors, say a measure costs $d$
here if its action on $H$ is bounded in modulus by
$dP_*^\times|H|+C_q i^{-q}\|H\|_\infty$ for every bounded $H$. Such an error
can be split as in (CE) by clipping its density and charging the singular part
to the negligible mass.

Let $Q$ be the sampled reference law using the conditional product of the
reached records at $V_N$. By (CW), including the sampling kernels, the full
sampled law is
$$
               (1+s_1\langle X,Y\rangle+O(b^{-3/2+\eta}))Q
$$
up to negligible variation. In this paragraph the clipped $X,Y$ are the
readings before projection. Under $Q$ the conditional law of $I$ given
$R_0,T,E$ is a kernel at $R_0,T$, and the marginal of $R_0,T,E$ is unchanged.
Consequently $Q H^\circ$ costs $O(b^{-5/4})$: replace the latter marginal
by the product given $T$ using the first cover estimate. The product term
integrates to zero by centring in $E$. Its inner marginal is $Q_{I\mid T}$,
which is dominated in the integrated sense by twice the original one plus
negligible mass by (CW), since $s_1 b^{2\nu}=o(1)$. This proves the indicated
cost also for arbitrary signed tables.

In the leading term one can replace $Q$ by the sampled joint law at cost
$O(b^{-2+2\eta+4\nu})$ by applying (CW) once more, using
$s_1\le C_\eta b^{-1+\eta}$. Return to the original forward history at
negligible variation cost. The local replacements just proved now give
$$
          P_* H^\circ
       = s_1\,\mathbb E[\langle X',Y'\rangle H^\circ]
             +\text{an error of cost }O(b^{-5/4+\epsilon/2}),
$$
where $X',Y'$ use only the respective end histories and $T$. Here and below
$\eta,\nu$ are sufficiently small compared with $\epsilon$. Polynomial bounds
from clipping can always be absorbed in the negligible mass. Errors relative
to the joint marginal on $I,T,E$ have the stated cost since that marginal
is dominated by a constant times $P_*^\times$ plus negligible mass by the
two comparisons above.

Localise the two forward computations on disjoint enlarged end regions by
`p-forward` with independent seeds. The shorter interval and (AC) give
integrated excess $O_D(i^{-D})$ at tolerance $C_\eta b^{-1/3+\eta}$
for these two regions given $T$. If the history at the outer end is needed,
include its raw inputs in the outer region. Use a fixed margin in the chosen
shorter radii. The same comparison remains true with private seeds. Replacing
the law in the last expectation by this conditional product costs at most
$C b^{-4/3+2\eta+2\nu}$ including $s_1$. Under that product the two readings
average separately at $I,T$ and $E,T$. Double centring transfers to the two
factors, giving
$$
 U=\mathbb E[X'\mid I,T]-\mathbb E[X'\mid T],\qquad
 V=\mathbb E[Y'\mid E,T]-\mathbb E[Y'\mid T].
$$
This proves (CE). In particular the disappearance of the leading term cannot
be deduced by averaging a common gauge at the root: the same rotation acts on
both factors. The shorter comparison and the alignment along the observed
strip are the steps that permit a separated signed expression after dropping
the auxiliary record.

<a id="lem-rectangular-count"></a>**Corners and the cell count when the gap is resolved.**
For a rectangular front the artificial cuts of a cubical annulus introduce vertices
as well as straight edges. The exponent needed at a stratum of dimension $m$ in a
fixed spatial polyhedron is strictly larger than $m/2$. This statement concerns the
cells covering a fixed held set, not the locations swept out as that set changes.

*Corner estimate.* Consider the product with a thin time interval of an axis-aligned
polyhedral cone in the spatial row, locally monotone in the coordinate directions
after changes of sign. This includes an orthant and the intersection of a reentrant
right angle with a coordinate half space. Use the full subcomplex on the occupied
side. At the vertex a positive exponent suffices. More generally if there are $m$
translation directions along the stratum, the projection estimate holds with some
exponent strictly greater than $m/2$. We give details since a cut through a rounded
opening cannot just be treated as a single edge.

The cone is a Lipschitz subgraph in the diagonal direction. On that graph the
potential construction of `lem-cone-transfer` gives, on smaller cubes, a potential
$B$ with zero tangential trace and second norm bounded by $Cs\|F\|_2$ at scale $s$,
using only one spatial reflection and a constant extension in time after subtracting
the gradient. The compactness used below holds for these potentials even without
a bound on all their first derivatives. In the reflected Fourier construction
$A^0$ is bounded in $H^1$. Its trace is precompact in $L^2$. Thus the spatial
primitives, with constants fixed, are precompact in $H^1$ on a smaller patch by
Poincaré. Reflection is a bounded linear extension on that space, so the corrected
potentials are precompact in $L^2$. Stationarity with their cutoff differences
is valid by translation into the held subgraph and smoothing as in `lem-front`.
It follows that the curvatures of bounded energy are precompact in local $L^2$,
by $\|\chi dB'\|_2\le2\||d\chi|B'\|_2$ for a difference of two potentials.

Difference quotients in the $m$ invariant directions have the uniform local
curvature bounds proved by contraction with the translation vector in `lem-front`.
The transverse absolute continuity argument of `lem-edge-transfer`, using sufficiently
many derivatives for Sobolev embedding in dimension $m$, gives
$\sup_F\int_{B_\theta}|F|^2=o(\theta^m)$ for unit energy on the larger cube.
For $m=0$ this follows immediately from precompactness. On the lattice use columns
in the primitive integer diagonal direction: adjacent column heights differ by a
bounded amount by monotonicity. Two reflected neighbours are joined by first
taking the coordinate steps towards the occupied side and then the other steps.
This gives the same bounded multiplicity and strong residual extension as in
`lem-cone-transfer`. The local primitive is single valued, since the occupied
portion of the spherical annulus is connected and the original potentials are
exact on the held graph. The fixed-ratio cutoff square gives $o(L_0^{-m})$
for the squared norm. Choose $L_0$ and iterate with `lem-hs`. Only finitely
many sign and orthant patterns occur in a cubical cut, so the strict margins
can be chosen common to this list.

*Counting the smaller intervals in (CE).* Take $r/g\le b^D$ with $D$ fixed.
Let $u=g b^{-M}$ with $M$ large after $D$, and suppose the layer and the
enlargements being covered have thickness at most $u$ and the mesh and stencil
margins needed in (AR) fit. Use only rings from $C u$ up to $c g$ about each
cell. This deliberately discards **all** the scales on which the two opposite
faces of the opening can be seen at once. For this count take a fixed rectangular
spatial shape, the intersection of the held row with the cubical annulus, and
the same shapes for the shorter comparison. In each axis the distinct relevant
planes are separated by at least $c g$, after merging coincident planes. Divide
the spatial footprint into boxes of size $c'g$. There are $O((br/g)^3)$ boxes
and only a bounded number of layers of covering cells. Within one box sort the
distances to the three nearest coordinate planes, replacing distances below $u$
by $u$ and above $c'g$ by $c'g$. Denote the sorted dyadic sizes by
$d_1\le d_2\le d_3$ and put $d_0=u,d_4=c'g$. Each class has at most
$C\prod_{j=1}^3(d_j/u)$ cells, by projecting on the axes. Between $d_j$ and
$d_{j+1}$ the limiting tangent pattern has at least $3-j$ invariant directions
in the row. Intervals straddling these distances or within a fixed power of
$b$ of them cost only boundedly many rings. There is no intersection with
a second parallel face on the retained scales.

Let $\kappa_m>m/2$ be the smaller-interval exponents for these patterns. If the
one-interval inputs of (AR) hold for the observations at the successive prefixes
with these exponents, the sum of squared tolerances is at most
$$
 C b^{C_0+3(D+1)}
   \sum_{d_1\le d_2\le d_3}
   \prod_{j=0}^3(d_{j+1}/d_j)^{3-j-2\kappa_{3-j}}
 \le C b^{C_0+3(D+1)-M\gamma}(1+\log b^M)^3,
 \qquad \gamma=\min_m(2\kappa_m-m)>0 .
$$
Here $C_0$ covers the fixed number of lost intervals in (AR) and at the plane
distances, independently of $M$. Fixed factors per ring are constants after
$M$ is fixed. Thus the count pays both powers required in `lem-cap-endpoints`
by taking $M$ large and the chart exponent small afterwards. This is why
the exponent below one in `lem-cap-transfer` does not prevent this particular
cover estimate for a resolved gap.

*Limit of the count.* The tangent estimate above is for the indicated occupied
subcomplex. A prefix of a cover need not be that subcomplex. To use the count
recursively one must control the extra occupied cells as the next cuts reach
their scale. The calculation also cannot take $D\to\infty$ at fixed chart
exponent. In particular it does not estimate the cost of filling an opening
narrower than a reached mesh.

<a id="lem-face-history"></a>**Keeping the geometry through all larger-ring prefixes in the filled case.**
We give a different construction for the second input of
`lem-middle-fill`. It resolves the geometric accumulation in
`lem-thick` for these prefixes. It does not assert the Wilson
projection estimate for every resulting domain.

*Using full links once the ring is filled.* Use concentric cubical
cuts, with a fixed spare factor in the radii. In the middle of a
filled interval retain the centre record on a complete product
of a spatial cubical annulus and the time interval. With the cuts
centred within $O(g)$ of the time-zero sphere, take their time
coordinate zero. Here $H\ll r$. Assign all remaining observations
to the respective end regions and enlarge the endpoints as in
`lem-thick`. Round to a cubical subcomplex, with the incident
plaquettes assigned once. This product is connected and simply
connected: the spatial annulus retracts to a two-sphere. Given
its centre record, sample a lift by independent central site
changes of a measurable representative. This is the conditional
law by Haar invariance. For a fixed lift take the conditional
joint law of the two enlarged raw endpoints. Under changes of
lift the two endpoints are transformed at disjoint vertex sets
(extend by identity elsewhere). The conditional marginal of
either endpoint transforms by the same rule and depends on
none of the changes at the opposite end. Thus averaging its
conditional product over the lift gives the product conditional
on the centre record. By contraction, the estimate given full
links implies the one given the centre record, including when
there are incident endpoint links. Now apply the endpoint
conditioning argument. Only this **filled** middle region was
lifted. No simply connectedness of a masked ring was assumed.

*Geometry in the covering recursion.* Work with full raw links
from now on. Represent the occupied region in space-time by
$K=K^+\cap K^-$, initially $K^+=\{t\le H\}$ and $K^-$ its time
reflection. Use ambient Euclidean distance in a chart containing
the rings, extending the construction by the original planes
outside the chart. Each change enlarges both regions by reflection.
In particular $K^+$ always contains $\{t\le H\}$ and $K^-$ contains
$\{t\ge-H\}$. Use the full induced graph on the occupied vertices
at every generation. Assign a link to a radial interval by its
midpoint, separately from this occupation rule. In the time
direction place the initial face one quarter of a microscopic
spacing past the last spatial link. Use incident
shell margins for stencils.

For an interval of inner radius $r$ and ratio $b$, take
$u=rb^{-d}$ and $w=\epsilon u$ with $\epsilon=b^{-c}$, $c>0$
fixed. Take a smooth ambient partition at scale $u$, with bounded
overlap and first and second derivatives bounded by $C/u,C/u^2$.
Multiply by a smooth cutoff equal to one on the part of the
middle annulus needing a collar, supported strictly within the
original annulus with distances at least $c' r$ to its two cuts.
For instance take the middle cuts at $8r,br/8$ and allow support
between $3r$ and $br/3$. Use a reflected partition for the other
side. Write $\chi$ for **any partial sum** of the first partition
after this cutoff. In place of the variable-radius union of balls
use
$$
      K^+_{\chi}=\{x:d_+(x)\le w\chi(x)\},                          \tag{FH1}
$$
where $d_+$ is the signed distance to the *incoming* upper face,
negative in $K^+$. Keep that same distance for the entire list
of cells of this interval. Use the final full sum for the whole
cover. The added links of one function lie in its support within
$w$ of the incoming face. When the two reflected supports are
far apart, order the two lists separately, allowing independent
partial sums on the two sides. None of the following bounds uses
exact reflection after the first step. For $t\ge0$ the lower
condition is automatic, and for $t\le0$ the upper one is automatic.
Thus the completed cover contains every required link of the
$w/2$ enlargement in the middle, allowing $o(w)$ mesh margins.
There is no need to add all links of a four-dimensional ball.

*Why the faces stay controlled.* Along a branch use $u_{j+1}\le
u_j/2$ (in the ring list below the ratio tends to zero), and
$\epsilon_j\le\epsilon_0$ with $\epsilon_0$ small. Each prefix
of one list counts as just one change along a branch. For either
face the reach after step $j$ is at least $u_j/(C_1\epsilon_0)$,
with $C_1$ independent of the depth. Here reach means the radius
of unique nearest point projection on both sides. We include
the proof since a sum of height increments in a fixed coordinate
system would not give this assertion.

A smooth face of reach at least $1/K_0$ has signed distance with
unit gradient in that tube. At distance $|t|<1/K_0$ the norm of
its Hessian is at most $K_0/(1-K_0|t|)$, by differentiating
the normal coordinates (the principal curvatures become
$\lambda/(1+t\lambda)$ with a consistent sign convention).
For two points $x,y$ of the new face and any fixed small
$\alpha>0$, consider $|x-y|\le\alpha/K_0$. Along the segment
$|d_+|\le w+\alpha/K_0$. Taylor's formula for
$d_+-w\chi$ gives, with $n_x$ the new unit normal,
$$
  2|\langle n_x,y-x\rangle|
  \le\frac{K_0/(1-K_0 w-\alpha)+C\epsilon_j/u_j}
             {1-C\epsilon_j}|x-y|^2 .
$$
For larger distances use the tangent balls of the old face.
At $x$ the old signed distance is $t_x=w\chi(x)$ and its
normal is $n$. The old tangent balls of radius $1/K_0$ give
$$
   |\,2\langle n,y-x\rangle\,|
       \le (1+O(K_0w))K_0 |x-y|^2 + C w
$$
by squaring the distances to their centres, since
$|d_+(y)|\le w$. Also $|n_x-n|\le C\epsilon_j$. Dividing by
$|x-y|^2$ adds at most $C_\alpha(wK_0+\epsilon_j)K_0$.
For $K_0=0$ use the segment estimate with zero curvature.
Choose $\alpha$ small, then $C_1$ large and $\epsilon_0$ small.
The new two-point constant is at most
$3K_0/2+C_2\epsilon_0/u_j\le C_1\epsilon_0/u_j$,
using $K_0\le C_1\epsilon_0/u_{j-1}$. This constant bounds inverse
reach: at a point $x+t n_x$ the squared distance to another
face point $y$ exceeds $t^2$ by at least
$(1-|t|C_1\epsilon_0/u_j)|x-y|^2$. The new face is smooth since
its defining gradient is bounded below and it is a single
normal displacement in the old tube. The proof allows arbitrarily
many changes of the tangent axes.

For every radius $s$ and either final face the signed distance
on a ball of radius $s$ about a face point differs from an affine
function of unit gradient, zero at that point, by at most
$C\epsilon_0 s$. Indeed stop just after the last $u_j\ge s$,
using the plane if none. Later changes move the signed distance
in supremum norm by at most $C\sum_{u_l<s}w_l\le C'\epsilon_0s$:
the sets are nested between the old domain and its parallel
enlargement of width $w_l$, with $w_l$ less than the reach.
Use the Hessian bound at the stopping scale on the ball, recentering
the constant. This applies also to larger fixed multiples of the
ball. In particular a ball of radius $s$ meets at most
$C_\tau(s/u)^{3+\tau}$ grid boxes of side $u\le s$ touching
one face for any fixed $\tau>0$ once $\epsilon_0$ is small.
To see this subdivide by a fixed large ratio $A$: the face is
within $C\epsilon_0 s$ of a plane, hence meets at most $C A^3$
children when $\epsilon_0\le c/A$. Take $C A^3\le A^{3+\tau}$
and iterate with a final bounded rounding. This count avoids
any bound on the area measured at the microscopic cutoff.

*Which annuli the children see.* Centre each nonempty added group
at the corresponding face of the updated prefix just before that
group. This moves a centre by $O(u)$ at most. Let $h$ be its
absolute time coordinate. For $s$ between $bu$ and $r/b^2$
use an interval of radii $s,bs$. Discard those for which
$s/b<h<b^2s$, at most four places in a geometric list. If
$h\ge b^2s$, only one face is present, since the other one is
on the other side of time zero. On every intervening scale it
is approximated by a plane with the error just proved. If
$h\le s/b$, the whole occupied part at each scale $s'\in[s,bs]$
lies within $C(\epsilon_0+b^{-1})s'$ of time zero and contains
the original central layer there. To verify this for the near
face use its affine approximation in a ball of radius $4s'$.
The half space on the time-zero side is contained in its domain.
Evaluation on the time-zero disc in this ball bounds the spatial
component of the unit gradient by $C(\epsilon_0+h/s')$, with the
outward sign fixed by the contained half space. For the other
face use the same reasoning if its distance from time zero near
this centre is also $O(h+w)$. This last condition requires care
when the two sides have been ordered separately.

To ensure it whenever a thin interval is needed, **pair** the
reflected increments as long as their supports are close. More
precisely maintain the following invariant in the recursion.
At entry to a thin interval the two graphs agree by reflection
throughout that interval with its stencil margin. For a partition
term whose active upper and reflected lower increments have heights
everywhere at most $C u$, reveal them as a single group of
diameter $O(u)$, maintaining reflection. For the other terms
reveal the upper increment and immediately its reflection. At the
prefix between such two steps only this one support and its
reflection differ, by at most $w$. For a child centred at the
second increment, both supports are contained in its inner ball
whenever $h\le s/b$, so the whole selected thin child annulus is
again symmetric. The heights in a single support differ by at
most its diameter. The estimate for the other face in this case
also follows by taking the reflected completed pair, which changes
signed distances by at most $w=o(s)$. At entry to a one-face
interval the other face is entirely absent with a spare margin,
and all descendants stay inside that interval. Use just the one
face there, including for the count. Equivalently one can maintain
reflected auxiliary changes outside the interval without observing
them. No step can bring a second face into this branch, since the
total later displacements are smaller than the spare margin.
Thus only a bounded number of scale ratios is lost per group.
There is no exception for each of the earlier thicknesses.

*Order of the comparisons.* The same margin argument as in
`lem-middle-fill` is needed here even for a filled layer. Write
$T=(C,T',D)$, retaining the middle observations $T'$ for (AC)
and putting the two end lists $C,D$ on the enlarged endpoints.
Choose $R$ in (AC) for the middle interval, so that its posterior
kernel uses only the original raw observations plus the completed
cover of (FH1). Allocate its sampling and posterior margins inside
$w/2$ and keep its whole footprint between $3r$ and $br/3$. For
instance one can take a reached mesh smaller than $w$ by a power of
$b$, with the exponent of $b$ in the chart chosen afterwards.
The support restrictions refer to the posterior kernel, including
the selected seeds. The bulk comparison in (AC) gives the bound
for $(I,C),(E,D)$ given $T',R$, up to the sampler error. Moving the
end observations then gives the bound for $I,E$ given $T,R$.
For the other comparison, of $R$ with $E$ given $T$, apply the
posterior kernel to the completed cover and **all** of $T$.
Use the sampler comparison jointly with the two end lists when
doing this. It is legitimate to keep the raw end links in that
comparison by `lem-sampler-cut`. Thus every child interval sees
the updated face away from all ancestor cuts. Dropping $R$ uses
exactly the two clippings of (MF4). In particular the comparison
of the cover is not asserted given the truncated list $T'$.

For precision, take a target exponent $\kappa_0>3/2$ for the
filled recursion, strictly below the bulk exponent. Choose
$\tau>0$ with $3+\tau<2\kappa_0$. The number of groups is
$O_\tau(b^{(3+\tau)(d+1)})$. With $h_0=256$ failures allowed in
(AR) it suffices to take
$$
  2\kappa_0(d-2-4-h_0+1)>(3+\tau)(d+1)+2\kappa_0 .
$$
The proof of (MF3) and (MF4) now applies, using the new count.
The factor $b^{-1}$ between the largest child outer radius
and the parent inner radius leaves the required separation for
the nested changes. In the notation here the largest child
**inner** radius is $r/b^2$, so its own covering side is at most
$u/b^2$ for fixed $b$.

If the recursion runs towards the microscopic cutoff, use ratios
comparable to $i^\delta$ at scale index $i$ and allow fixed
multiplicative constants in the ratio window. Choose the ratio
of the child list to be $i^\delta$ at the parent index. All
indices in this bounded list are $i+O_d(\log i)$, so the window
persists without multiplication of the comparison constants
through the generations. The nominal side $u$ uses the nominal
ratio. Stop at $r/a_K\le i^{P\delta}$, $K$ the bare index, with
$P>d+c+4$ enlarged for the sampler margins. At the first crossing
the ratio $r/a_K$ is still at least $i^{(P-d-1)\delta}$, and
$i=K-O_P(\log K)$. Hence all active enlargements before stopping
have $w\gg a_K$, and the stopping intervals still contain a power
of the bare index in mesh units. In the failure induction the
child indices are at least the parent index, and a bound $i^{-q'}$
is preserved as in (MF4) for $q'$ sufficiently large. This explains
why an unbounded number of levels before the ordered cutoff limit
does not require summing a fixed error over those levels.

The construction proves the control of the incoming shapes,
the count and the conditioning order. In using it one still
has to justify the Wilson comparisons at the stopping intervals
and the reached bulk comparisons for these faces, with either
one occupied half space in the scaling limit or the central
layer of vanishing relative thickness. In particular (FH1)
does not prove any assertion about extending gauge primitives on
the resulting discrete domains.

<a id="lem-filled-transfer"></a>**The filled interval through the covering recursion.**
We apply the comparisons of `lem-reached-joint`, `lem-bare-rings`,
`lem-sampler-cut` and (AR) with their standing Wilson inputs. Use
the straight history throughout. Here we address the propagation
for the filled input of (MF2), including the two kinds of faces
left over in `lem-face-history`. The opening is absent in this
part of the proof. In particular it is essential to have lifted
the complete centre record only after filling the middle interval.

*Order of the powers.* Use $3/2<\kappa_0<\kappa_1<2$, and first
choose $\tau,d$ as in `lem-face-history` for $\kappa_0$. Now choose
$c>d+6$, and take the reached spacing comparable to $w b^{-2}$,
with $w=rb^{-d-c}$. The local margins of order $(\log i)^C$ steps
fit in $w/100$ for sufficiently large indices. Increase $P$ in the
stopping rule to put the first reached level at least a growing
number of steps below the bare index at every nonterminal node.
The nonterminal graphs have diameter $O(b^{d+c+3})$ in their mesh,
the terminal graphs $O(b^{P+1})$ in theirs. Fix all these powers
before taking the ratio exponent $\delta$ sufficiently small for
the cited comparisons with spare powers in their tolerances. The
ratio window allows constant factors in both cuts, also when
passing from nominal index to reached index. Only the unweighted
joint graph comparison and the unweighted separated-annulus bound
of (AR) are used here.

Here is a useful extra consequence of choosing $c$ in this order.
The bound on inverse reach following (FH1) improves at a particular
parent to
$$
             K_{\rm new}\le C b^{-c}/u .
$$
Indeed the successive bounds $C_2\epsilon_j/u_j$ in that proof
are summed with factors $(3/2)^l$ going back $l$ ancestors.
The ratio of two consecutive such summands going backwards is
at most $(3/2)b_{\rm parent}^{-2}(1+o(1))$, by the two lost powers
in the child radius and $i_{\rm child}=i_{\rm parent}+O(\log
i_{\rm parent})$. This is uniform starting at a large index.
Hence, on a child of inner radius $s\le r/b^2$, the incoming
surface has inverse reach times the **outer** radius at most
$C b^{d-1-c}$. A fixed multiple of the whole child ball lies in a
normal chart of that face. No bound on the total change of the
normal relative to the original time direction is required.

In the one-face case choose a coordinate with largest absolute
normal component at the centre and reverse it if needed. The
component has magnitude at least $1/2$ and changes by $o(1)$ in
that chart. Thus in a ball with fixed spare margins the region is
the subgraph of a function of the other three coordinates with
uniformly bounded slope. This follows by integrating the signed
distance derivative along the chosen axis, using the curvature
bound in the tube. The graph differs from its tangent plane by
$o(S)$ on balls of radius $S$ between the two cuts. In the thin
case the same assertion holds for each boundary with the time
coordinate as axis, now with slope $o(1)$: use the containment
of the time-zero half spaces as in `lem-face-history` and the
bound on the rotation of the normal. In each time column there
is an interval containing zero, with total height $o(S)$ in a
ball of radius $O(S)$ throughout the intervening scales. These
claims allow the centre of a child to be on the most recent face
up to $O(u)$ at the parent scale, since $s\ge bu$. They hold
also on enlarging the incoming faces by a constant distance
$\le w/2$ at the current node. Use the two parallel enlargements
separately, intersecting the resulting regions. This gives the
same column description and contains the required neighbours of
the old region. For the graph cut from a mesh take precisely the
induced edges. Heights in consecutive columns then differ by at
most a fixed number of mesh steps. In the thin case the aligned
zero layer is present, using the original time-zero grid.

*End cuts and connectivity.* For the bulk comparison use just
the middle list $T'$ described above, keeping the removed end
lists as part of the respective endpoint variables. There is
freedom to increase the fixed factors in those cuts. In a
one-face chart write $y$ for the three base coordinates, $z$ for
the remaining one and use depth $f(y)-z$ for the graph $z=f(y)$.
For a thin layer use $y$ spatial and the time coordinate itself.
Distances in these coordinates have a common bounded distortion.
Use nested boxes in their maximum norm with sufficiently large
fixed margins, equivalently take constant-factor losses in the
original spherical or cubical rings. Coordinates not carried by
the new middle are assigned as in `lem-thick`. Take the held
reached graph $N$ in an enlarged middle annulus in the region
enlarged by $w/4$, leaving the whole enlargement and its sampling
margins within the part covered by (FH1). At a terminal interval
use the raw graph itself, choosing the middle list by the same
rule, without enlargement in the normal direction.

For clarity, one may take the part of this annular graph connected
to its central band. It contains all occupied vertices between
the two further interior cuts, separated from the first ones by
large fixed factors. In the thin case move vertically to the
zero layer and use paths in its three-dimensional annulus. In
the one-face case points whose base radius exceeds the inner
cut with room can move vertically to a common depth larger than
twice the inner cut. Points at smaller base radius already have
depth larger than that cut with room. Move on the common depth
by lifting coordinate paths in the base, inserting vertical
steps before a descent of the graph and after an ascent. The
bounded height differences keep the depth within a bounded
number of mesh steps of the chosen value. This gives the stated
connectivity with room, including the predecessors of the inner
observations at a nonterminal node. At a terminal node discard
any end fragments by assigning them to their respective end
lists. One can fill out the inner graph to a box and the outer
one to a full band, meeting $N$ at each end but separated off
$N$. Only bounded enlargements within the posterior margin are
made to the **held** graph. Neither end graph needs a lift across
an unobserved component. This is the connected-tree situation
of `lem-reached-joint`.

*Primitive across a transition region.* We give the changes needed
in the projection proof, since convergence of the occupied sets
by itself would not imply convergence of the energies in the
cutoff identity. Use units of an intervening radius $S$, with
rescaled mesh $h\to0$. In these units take the potentials $A_h$
of unit currents as in `lem-hs`, with bounded fourth norm and
bounded first differences in second norm, exact on the occupied
edges. Write $d_h\phi_h=A_h$ there. Use slightly larger collars
than the support of the cutoff differences. We require two facts:

* After passing to the subsequence of `lem-flat-transfer`, fix
  the constant of $\phi_h$ and extend it through the collar with
  strong convergence in first-order second norm to the primitive
  continued by normal integration of the limiting potential.
* Under the $O(n^4)$ vanishing cube averages of `lem-hs`, one
  can choose the extension with first-order second norm at most
  $C n^{-1/2}$ in these units, for $1\le n\le h^{-1}$.

For a thin layer fix the constant on the zero plane and use
$$
       \phi_h(y,0)+\int_0^t (A_h)_t(y,v)\,dv
$$
up to the two *constant* heights $\pm a$, rounding outwards
beyond all occupied columns in this collar, $a=o(1)$. Use oriented
mesh sums. The expression agrees exactly on the held vertices
by the column property. Extend constantly in time beyond those
heights at first. The tangential derivative of the integral at
either height has second norm at most
$C\sqrt a\,\|\nabla_h A_h\|_2$ by Cauchy-Schwarz. The time derivative
inside has vanishing second norm by the fourth norm bound. Thus
the extensions converge strongly in first-order second norm to
the extension constant in time, by compactness of the potential
traces on the zero plane. Add approximants to the desired difference
vanishing in a fixed neighbourhood of that plane, then take a
diagonal sequence as in `lem-flat-transfer`. For the quantitative
bound instead continue constantly from the **column ends**. A
horizontal difference on a face is realised by a horizontal step
at the lower of two upper heights and at most a bounded number
of vertical steps, with the reverse choice on the lower face.
The second norm of these increments divided by $h$ on the base
is bounded by $C n^{-1/2}$. Indeed in each column the squared
value of a component at any specified height is bounded by
$C(n\|A_h\|_{2,\mathrm{col}}^2+n^{-1}\|\nabla_h A_h\|_{2,\mathrm{col}}^2)$
on an enlarged column by the one-dimensional trace inequality.
Sum on the base, using $\|A_h\|_{2,\mathrm{loc}}\le C/n$.
Inside use the latter bound directly, with the same face paths
for differences straddling a column end. Subtract a common constant
by Poincaré on the product collar and cut off as in `lem-hs`.

For one face there is a uniform reflection extension on each
boundary chart. In mesh indices let the last occupied height be
$p(y)$ and map an exterior vertex $(y,l)$ to $(y,2p(y)-l)$.
Adjacent exterior images can be joined inside by a path of bounded
length, descending first to the lower available height. The
same applies across a boundary edge. Multiplicity is bounded:
the base positions are neighbours and the image height determines
the original height to within boundedly many choices. Hence the
extension on a smaller box has first-order second norm bounded
by a constant times that on the occupied part of an enlarged
box. Use boxes of fixed small relative side around the boundary
in the transition, and interior boxes away from it. They can be
taken with a connected chain of occupied overlaps of volume
bounded below, since the limiting occupied collar is a half
annulus and the faces converge to a plane. On each boundary
box Poincaré modulo a constant follows by the same reflection to
a smaller full box and ordinary Poincaré there. Compare constants
on the overlaps, then use a smooth partition on the collar.
This gives the quantitative bound, even $C/n$, by the vanishing
cube averages. All boxes for the reflection stay away from both
end cuts and the inner hole.

For strong convergence take a subsequence of the bounded extensions
converging in second norm. In the limiting occupied half the gradient
of the resulting primitive is $A$, the strong local second-norm
limit of $A_h$. The desired continuation $\Phi$ to the free half
has that trace and is obtained by integrating the normal component
of $A$ from the limiting plane. Use orthogonal normal coordinates
only in the continuum. Extend by the occupied primitive on the
other side. Approximate $\Phi$ in first-order second norm on the
enlarged collar by smooth functions. On the occupied vertices
subtract the restriction of one such smooth function from
$\phi_h$. Its difference norm is controlled by the second norm
of $A_h$ minus the corresponding smooth gradient on occupied
edges. This converges to the norm on the limiting half, by strong
convergence and the vanishing volume of the symmetric difference.
The value norm has the same property by compactness of the
extensions. Extend just this residual by the bounded reflection
construction and add the smooth function back. Taking the smooth
approximation error to zero diagonally proves the first fact.
Reflecting the full primitive without this subtraction would not
justify strong convergence of the derivatives on the other side.

*Consequences for the complete two-end law.* In a one-face limit
$F=dA$ vanishes on the occupied half and is closed and coclosed
on the open free half away from the outer record. Its tangential
trace is zero on the separating plane: the global form is closed,
zero on the other side, so the weak boundary term for closedness
vanishes. The shrinking inner hole makes no additional term, by
the local second norm and removal of a point in four dimensions
with a cutoff whose derivative tends to zero in second norm.
Reflect with tangential components odd, normal components even.
The closedness terms at the boundary vanish and the coclosedness
terms cancel by reflection. These statements can also be obtained
by pairing on the free half with the sum and difference of the
reflected smooth forms, cutting the vanishing boundary components
off in a shrinking strip. The limiting symbol in `lem-flat-transfer`
is the Euclidean Maxwell symbol in any orthogonal axes. Thus for
an outer current at radius $L_0$ the same $C L_0^{-2}$ interior
bound holds. In the thin case use the zero-plane argument of that
lemma directly.

In both cases the cutoff-square identity in `lem-flat-transfer`
now applies with the strong extensions above. On the limiting
occupied interior $A-d\Phi=0$ if that interior is present, and
on each free side the tangential components are normal integrals
of $F$ with the normal component zero. Thus the cutoff square
is $O(L_0^{-4})$. This proves the directional bound uniformly
over the incoming sequences by taking subsequences, allowing
arbitrary limiting normals. In the approximation-number estimate
the second extension bound gives exactly the $C/\sqrt n$ error
of `lem-hs`, with the same $O(n^4)$ conditions; the commutator
estimate concerns the full-grid potential and is unchanged.
The projections onto intermediate full bands still have the
exponential remainder there, since subtracting gradients on
the held graph plus a band uses only exactness and polynomial
size. The last fixed number of bands therefore pays for the
Hilbert-Schmidt norm without a factor counting the boundary
links. Iteration gives every exponent below two, with the same
fixed losses at the ends. In the sequential compactness argument
$r/S\to0$ means that the transition moves away from the inner cut
of this particular interval. Uniformity beyond a fixed multiple
of the inner radius follows by contradiction, taking those
multiples to infinity as in `lem-flat-transfer`.

At a terminal node apply the bare graph comparison using this
projection estimate to the two enlarged endpoint regions given
the connected middle graph. At a nonterminal node apply the
unselected reached comparison on the connected enlargement to
the two reached input regions given $V_N$. The graph comparison
includes the same canonical correlations and the same conditional
means for both the joint and conditional product laws. It is used
**before** conditioning at fixed values. Specifically in the sampler
law put $\nu=\mathcal L(a\mid V_N)$. Its average excess against
$\mathcal L(a\mid V_N,V_O)$ is negligible at tolerance
$O(b^{-\kappa_1})$ by the joint comparison. Item 2 of (AC) and
convexity give that bound also for the two kernels given $R,T'$
with and without the outer end list. Clipping against the common
$\nu$ and then applying the same inner sampling kernel proves
the bound given $R,T'$ for the augmented endpoints. Use just the
part of $O$ needed to generate the outer observations and outer
endpoint inside the polynomial graph. If an entire exterior is
wanted, pass from its microscopic boundary by the original
plaquette Markov property. This avoids any graph diameter
depending on the physical period.

The endpoint reassignment and the cost of $R$ are now in precisely
the order in `lem-face-history`. With the strict exponent slack,
(MF4) with the filled count proves the comparison at exponent
$\kappa_0$ down to the last bare intervals. Any desired power in
the failure bound is allowed, as the powers in the graph and
sampling margins were chosen before the moment order. This
proves the second input of `lem-middle-fill` **relative to the
Wilson inputs cited at the start**, for the fixed-period sequence
where they hold uniformly. The argument does not pass an estimate
on a conditioned boundary through an infinite-volume limit. It
also does not apply the thin-column extension when any part of
the zero plane in the transition is absent.

<a id="lem-round-masks"></a>**One family of smooth masks throughout the recursion.**
The column argument of (MF1)--(MF4) permits a choice which removes
all intersections of the lateral column boundaries with the edges
of the banks from the cost of the microscopic cover. We describe
the construction and the ordering of the powers. This concerns
the global list of observations; it makes no regularity assertion
for Wilson configurations.

Use normal distance $x$ and nearest projection $p$ on the sphere in
its fixed tubular neighbourhood. Choose a maximal $g$-separated
net on the sphere. At its sites take nonnegative smooth functions
$\psi_j$, equal to one at intrinsic distance at most $g$, zero past
$2g$, with uniformly bounded derivatives in units of $g$ through
every fixed order. Use a single smooth radial profile in normal
coordinates. There are constants $a_j\in[1,2]$ such that, for
**every** subset $M$, with $m_M=\sum_{j\in M}a_j\psi_j$,
$$
     |m_M-1/2|+g|\nabla m_M|\ \ge c_0>0                            \tag{RM}
$$
everywhere. Here $a_j$ denotes a bump amplitude only in this
paragraph.

Here is a deterministic choice. Colour the net with boundedly many
colours so the closed supports enlarged by $g/4$ within one colour
are disjoint. Induct on colours maintaining (RM) for all subsets so
far with a possibly smaller uniform lower bound at each colour.
It starts at $1/2$. In one new support there are only boundedly many
old subsets to consider. Where the new bump and its scaled derivative
are both sufficiently small the old margin persists for every new
amplitude. This includes the set where its value is sufficiently
small, by nonnegativity and the uniform second derivative bound.
On the remaining compact set a forbidden amplitude for an old sum
$m$ is a critical value of $(1/2-m)/\psi_j$. Sard's theorem for
the smooth function of two variables excludes a set of measure
zero, also for the finite union over old sums. Thus some amplitude
in $[1,2]$ gives a positive margin. The maximum attainable margin
is uniformly positive: otherwise rescale around a failing site,
extract the finitely many smooth profiles and amplitudes on a fixed
enlargement by compactness in every derivative, and apply the same
argument to the limit. The old positive margin passes to the limit,
and the amplitude obtained there works along the subsequence by
first-derivative convergence. Independence of choices within a
colour and the bounded number of colours prove (RM).

Take $f(x)=0$ for $|x|\le g$, equal to one for $|x|\ge2g$,
strictly increasing in $|x|$ in between with positive derivative
in the open transition, using a fixed smooth profile in scaled
units. Take a smooth nondecreasing saturation $s$ equal to the
identity up to $3/5$ and one past $9/10$. Define
$$
 D_M=\{(x,p,t):\ t^2/H^2\le 2s(f(x)+m_M(p))-1\} .                 \tag{RM1}
$$
Outside the normal chart take the complete layer. Intersect with
the large spatial box only at the remote boundary. Here $H$ is
the half-width used for recovery, $g/H$ at most a fixed polynomial
and growing by a power. The empty mask stays outside $|x|\le g$,
and the complete mask is the exact rectangular layer. At the
bare cutoff take the induced cubical subcomplex (a cell requires
all its vertices) and the centre record of `lem-centre-record`.
Adding a bit only adds coordinates in a column of diameter $O(g)$.
A coordinate can first appear at different bits in different
orderings. The record of the increment is the set difference for
the two masks in that ordering. For the middle fill use a slightly
wider selection of column centres than $[3r,br/3]$ if necessary
to cover the middle with its stencil margins. Since all dependencies
on bits have range $O(g)$, the child intervals see exactly the
updated masks as before. The martingale and the induction use
deterministic nested lists, so no disjoint partition of the
increments valid for every ordering is needed.

The boundary has reach at least $c H^2/g$ uniformly. Indeed where
the time derivative of the defining function is small in units
of $1/H$, its spatial gradient is bounded below by $c/g$ by
(RM) and the radial transition. If $f$ is close to zero use (RM),
and otherwise the radial derivative is bounded below since
$f\le 1/2+o(1)$ there. The two directions are orthogonal. The
Hessian is at most $C/H^2$. The two-point tangent-ball argument
of (FH1) applies to the defining function by Taylor's formula
between any two nearby boundary points. Distant pairs cost at
most twice the reciprocal distance. Likewise the spatial footprint
at zero has reach at least $c g$ and the same gradient bound on
its boundary. All changes are contained within $2g$ of the sphere.
These conclusions are uniform over subsets without any union bound
in the Wilson law.

*Cost of a collar at the first $d$ radii.* Write $r$ for the
inner radius, $b=k^\delta$ as in (MF1), and work in the middle
with constant spare factors to both ends. Use $s_0=c_1 H^2/g$
with $c_1$ small. Its ratio to $br$ is bounded below by an inverse
power of $k$ throughout this window. The recursion for the cover
can start and finish **below** $s_0$. Choose a separate ratio
$B=k^\alpha$ allowed by the filled comparison, and a covering
side $u=s_0 B^{-D}$ for a large fixed $D$. Complete the record
to that of an enlargement as in (FH1) with width $w=B^{-c}u$,
cut off away from the ends, equal to the constant enlargement
in the interior where the posterior kernel will be used. Use the
single exterior signed distance of $D_M$ in its tube. Reveal the
new quotient edges and full plaquettes, allocating each at its first
occurrence. Each increment fits in its $O(u)$ box with a microscopic
margin. The number of groups is bounded by
$$
                  C(br/s_0)^4 (s_0/u)^3 .
$$
Cover by $s_0$ boxes first, then use the bounded slope face in
each. The cruder four-dimensional count at the first scale is
harmless. At every prefix the new inverse reach is at most
$C/s_0+C B^{-c}/u$ by the proof of (FH1). With $c>D+4$
this is $O(1/s_0)$. In particular all child balls between $Bu$
and $s_0/B$ see just one face with the bounds of
`lem-filled-transfer`. In this use $D$ may be very large. The
choice $c>D+4$ affects only how fine the **incoming** mesh of
the masked problem must be. The comparison for a child starts
an independent filled recursion at its own powers; no graph
of diameter $B^D$ has been put in its reached chart.

Here are details for the centre record of these children. Choose
a coordinate in which the occupied part is a subgraph. In the
child interval keep a complete middle subcomplex with rectangular
base of side a sufficiently small fixed fraction of the outer
radius, floor a constant times that side below the centre and
ceiling the last occupied site in each column. Choose the floor
strictly below every ceiling by the slope bound. Over a central
base box of side a sufficiently large multiple of the inner
radius lower the ceiling to a constant depth just larger than
the inner radius, below all the ceilings on that central base
box. The new floor and the lowered ceiling fit with room since
the ratio grows. This removes the inner ball and leaves the
whole occupied part between intermediate cuts, up to the fixed
factors and one mesh margin. Every vertical column of this
subcomplex runs to the same floor, including over each base
cell where the ceiling is the minimum at its vertices. Vertical
contraction to the floor proves simple connectivity. Assign
all removed readings to the end regions. The lift argument of
`lem-face-history` and the one-face recursion therefore apply
without any topology assumption on the global mask.

Use $D-O(1)$ selected intervals in (AR) for each increment
with the filled exponent $\kappa_0>3/2$. With the fixed loss of
$h_0$ terms there, the sum in (AS) is at most
$$
       C_D(br/s_0)^4 B^{(3-2\kappa_0)D+O(1)} .
$$
For every prescribed power of $k$ this is smaller than its
reciprocal by choosing $D$ sufficiently large after $\alpha$.
The probability costs are negligible since the list is polynomial
and every accuracy is available for the filled comparison. This
proves the negligible excess at that tolerance for the **additional
centre record** versus the outer endpoint given the original
interval observations. The ordering of the two mesh limits is
important. For fixed $k$ first take the bare mesh sufficiently
fine that it is $o(w)$, then use the uniform estimates, then
let $k$ grow. The original layer has not been made thicker in
the martingale for (H1'').

<a id="lem-mask-centre"></a>**Recovering the full raw cover despite multiple joins.**
It is not legitimate simply to assert simple connectivity after
two different columns have been filled. There is a way to use
the straight Wilson sequence to resolve this issue for (RM1).
The argument uses the full-group spatial proxy (1) in
[the spatial reconstruction](../Archive/06-Spatial-reconstruction/YM4_Spatial_Proxy.md)
and the small common frames of `lem-nested-frames`. It does not
replace the action by an action on the quotient.

Use nested middle annuli, with fixed spare factors as above.
Let $U_0$ be all the raw links required by a posterior kernel
supported within distance $w/4$ of $D_M$ in the innermost of
these annuli. Let $C_+$ be the enlarged centre data just paid
for, including the old data. Take a constant enlargement of
width $w$ on the larger annuli. Thus the links of $U_0$ and
their incident vertices have a margin in that region. Let $E$
be the outer raw endpoint and $T$ the original interval data.
At fixed compatible period, the joint law of $U_0,T,E$ is
within negligible variation of a kernel of $C_+$ retaining
$T,E$, in the ordered upper limit. In this assertion the
kernel does not use $E$. We give the proof because the same
assertion for endpoints capable of completing a cycle outside
the enlarged region would need additional information.

Draw two copies of the microscopic field conditionally independently
given $C_+$. On the enlarged region their ratio on each oriented
edge is central, say $z_e$, and
$\prod_{\partial p}z_e=1$ on every included plaquette. The desired
claim about the ratio is
$$
                \prod_{\ell}z_e=1
      \quad\text{on all closed paths of the graph of }U_0 .         \tag{MC}
$$
This event will have negligible failure. Each copy has the
original unselected law on average. A private true forward history
can be attached to each, using common independent seeds for the
spatial measurements in the two copies.

*Paths needed for (MC).* First describe the continuum geometry
only to select microscopic paths. A loop in the $w/4$ enlargement
can be moved inside $D_M$ by the nearest point retraction in
its outer normal tube. Project vertically to time zero using
the interval property of (RM1). With margin inside the spatial
footprint one may work on the set
$f(x)+m_M(p)\ge 1/2+c_2$ with a small fixed $c_2>0$.
Indeed push the points in the intervening band up the spatial
gradient until this threshold is reached. Its norm is bounded
below by $c/g$ there by the proof of (RM). Take the positive
part of the time needed to reach that level, so this is a
continuous homotopy moving points by $O(g)$. These changes
stay inside the enlarged annulus, with the original spare
radial margins. The stronger footprint has spatial clearance
at least $c_3 g$ in the original one, by the upper derivative
bound. In particular this part of the proof uses no bound on
the length of the microscopic loop.

Move a point of that footprint along the normal away from the
centre of the opening, taking it to its own bank at $|x|\ge 3g$
if necessary. On each side this preserves the threshold. At
a change of side the whole normal segment between the two banks
is available since $m_M(p)\ge 1/2+c_2$. After subdivision and
a small perturbation within the clearance, each loop is therefore
a succession of paths in the banks and such normal crossings.
One can first approximate by a piecewise smooth transverse loop
in the slightly weaker footprint with $c_2/2$, preserving the
clearance. Round each crossing tangentially to a deterministic
net of sufficiently small fixed spacing times $g$; the derivative
bound permits the short rectangles between the two crossings.
Keep only net points with $m_M\ge 1/2+c_2/4$.

Within each bank all connecting paths may be taken through one
bank root, using a fixed enlargement towards both end cuts.
Indeed in coordinates $(x,p)$ centred tangentially at the ring
centre we are in a product chart of bounded distortion on the
shrinking region. Use cubical annuli there and fixed losses at
their ends. For the positive bank take $x\ge3g$ and remove the
inner cube. This half of the annulus retracts by changing $x$
at fixed $p$ to an intermediate positive depth above the inner
radius and below the outer radius. If $p$ is within the inner
base, the starting depth is already above the inner radius.
The target rectangle is contractible. The negative bank has
the reflected contraction. Thus a generating list consists of
one path from the negative to the positive root for each available
net crossing, compared with one reference path when there is any
crossing. A loop contained in a bank needs no generator. The list
is polynomial in $k$. Shrinking the inner cut and increasing the
outer one by fixed factors throughout these choices is allowed
by starting with larger margins in the middle interval.

All assertions about $z$ here are discrete. The preceding homotopies
are used with spare space in the enlarged complex. To see the
passage, subdivide a parameter rectangle for each homotopy until
the images of its little squares have diameter less than one
bare spacing. Round the vertices to lattice points, join neighbours
by coordinate paths and fill each little boundary by elementary
plaquettes in a box of bounded mesh diameter. Use the original
lattice path on the input edge of the rectangle, subdividing it
with repeated vertices if needed. The rounding stays within
the spare width for sufficiently fine cutoff. The same argument
compares any two choices of close polygonal representatives.
There is no probability cost for the number of plaquettes in a
homotopy, as their central products are exactly one. This explains
why no union over microscopic loops is being used.

*Measuring the generators.* The following choice of the spatial
proxy ensures exact covariance for a central cocycle. On each
spatial blocking cube first put its internal tree links to one by
a tree based at the retained centre. Choose a measurable minimiser
of the gauged block cost and compose with that tree change. This
is a minimiser of the original cost, as allowed in (1) of the
spatial reconstruction. If the inputs in this block change by a
central gradient, the tree-fixed array is identical and the
minimising matrix at the retained centre is unchanged. At a
crossing between two blocks all terms of the face mean acquire
the same central factor, the product of $z$ along the path from
one retained centre to the other. The paths used differ by
plaquette fillings in the union of the two blocks with the
intervening bonds. The
projection of the mean and its fallback respect multiplication
by a central group element by bi-invariance of the matrix metric.
The initial independent site frames can be taken equal, since
they commute with the *central factors*. Induction proves the
same rule at every coarse edge whose complete stencil, including
the fillings, lies inside the measured footprint. At each retained
centre a change of resolution has factor one. One may take a
fixed enlargement of the proxy stencil for this argument: the
tree paths and fillings lie in the current or two adjacent blocks
and the sum of the previous physical spacings is geometric.
This argument does not choose one site trivialisation of $z$
on the whole region.

For each root path use a spatial mesh comparable to a sufficiently
small constant times $g$ for the normal crossing, with bounded
rounding into the available rectangular clearance. In a bank one
can travel towards its root using progressively larger meshes.
Here are details about the inner cut. With $p$ fixed one first
increases depth in the bank if necessary, then travels tangentially
at depth larger than twice the inner radius. A path from the
crossing to that depth starts outside the inner base with a spare
factor, so that on the normal portion its clearance from the hole
and the bank edge is bounded below by a constant times the depth,
up to the chosen outer margin. More explicitly one can take the
common travel depth a small fixed fraction of the outer radius,
with the inner radius smaller by a large fixed factor. At mesh
$a$ move to depth at least $C B a$ before passing to the next
mesh $B a$, and choose a retained centre within $O(Ba)$ of
the chosen normal line. Use the intervening finer mesh for that
move and the measured matrix at the centre to change frame.
Use the last comparable or shorter jump so that the top mesh
is a sufficiently small fraction of the common travel depth.
Paths along the curved bank can be rounded by coordinate steps
within a fixed multiple of their mesh. Use a fixed number of
jumps of ratio at most $k^{\delta_1}$ above the crossing mesh
for small fixed $\delta_1$, since the ratio of the largest
diameter to $g$ is polynomial in this window. If a full jump is
not available at the end, one may instead travel at most
$O(k^{\delta_1})$ links on the last grid. All the stencils fit
in the larger observed annulus, and the normal crossing and bank
paths represent the same cycles as above by the plaquette
argument. Only the time-zero part of each stencil is needed
for the measured operation.

Form the product of the measured links and the indicated measured
changes of resolution around each generator. By the exact rule its
value in copy two is its value in copy one multiplied by the
central period of the rounded path. In **each** sample every such
product tends to the identity off negligible probability. Indeed
in the common frames of `lem-nested-frames` the error per measured
edge is at most $\Delta$ there and the error at a change of
resolution is $O(B^{5/2}\Delta)$, by the block minimisation
calculation preceding (WTG). Use that calculation in the full
group before its projection to adjoint matrices. The comparison
frames telescope along the closed path. With $\delta_1$ and
the moment slack small, $C(1+B^{5/2})\Delta=o(1)$ by the strength
lower bound. The number of changes per path is bounded, and the
number of sites to which the high moment bounds are applied at
and above the crossing mesh is polynomial. Below that mesh use
the uniform spatial proxy estimate of (1) directly from the
microscopic row, without a union over finer sites. The common
gauge of a true history is used only to bound the measured
products on that sample. The two true gauges need not agree.

The centre of the compact connected semisimple group is finite,
so the minimum distance of a nonidentity central element from
one is positive if any such element exists. Two generator
products in a sufficiently small ball about one must therefore
have central ratio one. This proves (MC). It is the use of
long paths on successively coarser grids that distinguishes
(MC) from an estimate obtained by summing fine plaquette
errors over a macroscopic filling.

*Kernel conclusion.* Given $C_+$, resample $U_0$ independently of
$E$ from its conditional marginal. By (MC) the two $U_0$ records
are in the same central site orbit off negligible joint probability,
by path integration on each component. Average over uniform central site changes on the vertices of
$U_0$ in each copy. The variation comparison follows by
averaging the conditional laws over the orbit of the original
sample and of the independent draw: for each bounded table of
$U_0,T,E$ the two orbit averages agree on (MC). Haar invariance
keeps $C_+,T,E$ fixed since $E$ is disjoint from the vertices of
$U_0$. This proves the joint kernel assertion. Composing with
the posterior kernel of `lem-sampler-cut` costs only its own
variation error. Hence the cost of the additional centre record
in `lem-round-masks` controls the exterior dependence of the full
reached record and its posterior seeds in this geometry. The
argument does **not** separate two endpoints that themselves
supply paths across an unobserved opening.

<a id="lem-thick"></a>**The shapes in the induction (`lem-thick`, partial).**
The proposed construction is to start with a layer of thickness $H\ll g$, with its
edge rounded on scale $H$. At step $j$ enlarge the observed region $K$ by
$$
                 K'=\bigcup_{p\in K}\overline B(p,C w_j\chi(p)),
$$
where $0\le\chi\le1$ is a partial sum of a smooth partition of unity of scale
$u_j$, and $w_j\le b^{-c}u_j$. Each new summand adds observations within a
cell of diameter $O(u_j)$. A taper at the outer end can be incorporated into
the partition. There is a necessary correction to the proposed scales.

*Thickness.* In a patch where $\chi=1$ with room, a layer $|t|\le H$ becomes
$|t|\le H+Cw_j$. If $H\ll b^{-c}w_j$ and $w_j\ll b^{-c}g$, a ball centred
on the new upper face of radius $4(H+Cw_j)$ sees two parallel faces a fixed
fraction of the radius apart. It avoids both original exceptional windows at
$H$ and $g$. Hence the assertion of flatness outside those two windows is false
even for one step. For constant parallel enlargements the correct half-thickness
is $H_*=H+\sum_j C w_j$. For $s\ll H_*$ there is just one face and for
$s\gg H_*$ the two faces lie within $2H_*$ of the central plane. Thus one
exceptional window about $H_*$ suffices in this case.

For varying enlargements one does have, in the original coordinates, the
following bound on the *sum of the scalar displacements*. Let $r_j=Cw_j\chi_j$
with $\|\nabla^2\chi_j\|\le C/u_j^2$ and $u_{j+1}\le u_j/b$. In a ball of
radius $s$ subtract the affine Taylor polynomials of $r_j$ for $u_j\ge s$
and zero for the other indices. The remainder is bounded by
$$
 C\sum_{u_j\ge s}w_j(s/u_j)^2+C\sum_{u_j<s}w_j\le C b^{-c}s .
$$
The boundary of the union of balls is an envelope. It is not obtained by
adding these scalar functions at fixed points. The bound alone gives neither
uniform control of that envelope nor extension of the primitive across both
faces. For example an ordinary extension of arbitrary data on a thin domain
would need to control constant normal continuations even as its volume tends
to zero. The trace and energy bounds in `lem-cone-transfer` use more information.

*Moving the artificial cuts.* There is freedom to avoid corners produced
solely by assigning interval observations. Suppose $T$ is the retained list
and the remaining interval observations $C,D$ are supported near the inner
and outer ends respectively. If
$$
       \mathcal E_\delta((I,C),(E,D)\mid T)\le t,\qquad \delta<1/4 ,
$$
then
$$
 \mathcal E_{\delta'}(I,E\mid T,C,D)\le C_0t,\qquad
       1+\delta'=(1+\delta)^2/(1-\delta)^2 .
$$
To prove this, clip the joint density against the conditional product at
$1\pm\delta$ and normalise at cost at most $2t$ in variation mass.
In the reference product, conditioning on $T,C,D$ leaves the remaining two
arguments independent. If $f$ is the clipped density before normalisation,
the new conditional ratio is $f$ times its conditional average divided by
the product of its two one-argument conditional averages. All four factors
lie between $1-\delta$ and $1+\delta$. Restore the original law by integrated
disintegration, which costs only a constant multiple of $t$ also for the
conditional product. This is the same clipping argument as in the
[sparse decay calculation](../Archive/03-Conditional-prediction/YM4_Sparse_Conditional_Decay.md#closing-the-induction-on-distance).
It applies to the local centre records by assigning each whole plaquette to one
list and allowing one lattice spacing of margin. It does not require that the
newly conditioned observations be known before making the comparison.

For example, in a half space near the inner cut one can remove a smooth
indentation containing the inner ball instead of intersecting a plane with
the cut sphere. In coordinates $z\le0$ for the held side move the boundary to
$z=-A r\chi(x'/Br)$, with $\chi=1$ on the unit ball and zero past radius two.
If the centre lies within $2r$ of the plane, $A=4$ and $B>4$ suffice with
the tangential origin at its projection. The removed observations are within
$O_B(r)$ of the centre and are assigned to $C$. The new slope is $O(A/B)$.
In a half row apply this construction in the row itself. These changes lose
only fixed factors in the ratio of radii with strict exponent slack. This
removes this particular intersection corner, without proving that all later
prefixes have the required geometry.

*Cutoff range.* For bounded lists in `lem-averaged-rings` one needs an
unconditional comparison by a factor two plus negligible mass on separated
annuli. In the range of `lem-sampler-cut`, local draws with disjoint seed
sets allow the two groups to be replaced together by two reached patches.
For disjoint patches the no-held-set argument of `lem-bare-rings` applies
to the joint comparison of `lem-reached-joint`. In the bare window the
same proof uses no reverse steps. This uses the scale powers at the local
index, with fixed slack between the patch sizes and the separation. It
does not prove a one-interval estimate with an arbitrary observed prefix.
The bounds on such prefixes and their count through the change of thickness
remain to be proved.

<a id="lem-beyond-mass"></a>**Rings beyond the proposed rotation length (`lem-beyond-mass`).**
The slow term of `lem-cap-transfer` comes from the rescaled jump of a linear
primitive. A positive angular term as in `lem-slit` suppresses this jump at
distances large compared with $e_B=(X/m_0)^{1/2}g$. With the sharp strength
this length is of order $k^{1/2}g$, beyond the small charts used in
`lem-reached-joint`. The rings in `lem-tube` can start at $r_0=k^Cg$.
Thus one can try to handle the interval from $g$ to $r_0$ in a single graded
region. The corresponding estimate for the Wilson law is open.

*Graded field.* Let $\Omega$ be a part of the sphere over which the gap is unrevealed, with any front at the
scale $g$ or above. Consider a region of side $k^{C'}g$, and let $t$ be the distance from the observed row. Let
$a_m$ be about $b^{-M}g$ and $\lambda=(\log k)^A$ with a large $A$. For $j\le m$ let $D_j$ be the links of $V_j$
with $t\le\lambda a_j$. At the coarsest level, where $\lambda a_j$ exceeds the region, take all links. The field
$\mathsf W=(D_j)_j$ has the mesh $\max(t/\lambda,a_m)$ up to constants. Let $\mathsf W_N$ be the links of $V_m$
next to the observed row. There are at most $C\log k$ levels and $k^{C''}$ links.

*The mesh must follow the height $t$.* The count below needs $b^{C_1\gamma}>k^{2C'}$ and $M>C_1$. So $b^M$ is a
large power of $k$, and it exceeds $X^{1/2}$. On the uniform mesh $a_m$ the field has the size
$X^{-1/2}a_m^{-1}$ at every height instead of $X^{-1/2}t^{-1}$, and the cubic terms are not small. For the same
reason `lem-reached-joint`, which needs $b^{C}\le X^{c}$, does not apply.

<a id="est-graded"></a>**Estimate `est-graded` (open).** The law to be compared is
the joint law of the retained variables, with $\mathsf W_N$ held in the final
comparison. The following are the two required steps.

1. Up to negligible integrated variation, obtain a normalised density in one
   gauge chart, or a compatible system of charts, with the Hessian and the
   free estimates of `lem-density`. Include the site-frame Jacobians. The
   angular part of the reference form must include the rotation contribution
   of `est-mass`, with the mixed block accounted for.
2. The local replacement of microscopic records by kernels of $\mathsf W$
   must hold jointly for the observations and the endpoints used in (AC).

Here negligible means $O_q(k^{-q})$ for every fixed $q$. Small variation alone
cannot be differentiated. The proof below separates a local kernel comparison,
a calculation on a smooth chart and the passage back to the normalised law.

<a id="lem-layers"></a>**Lemma `lem-layers` (one reverse integral).** The part of
the argument that compares Hessians of normalised integrals can be proved
without an estimate uniform in the number of variables. Let $x$ denote the retained
coordinates, $y$ the integrated forest coordinates, with Lebesgue Jacobians
included in $S_*$. In one chart write
$$
 S_*''(x,y)=
   \begin{pmatrix} A&C\\ C^*&D\end{pmatrix},\qquad
 H_0=\begin{pmatrix} A_0&C_0\\ C_0^*&D_0\end{pmatrix}.
$$
Use a constant flat matrix with $D_0\ge c X$. Suppose the block rows of $H_0$
are exponentially summable with bound $CX$ and those of $S_*''-H_0$ with
bound $\epsilon X$, uniformly on the extended integration space, where
$\epsilon\ll c$. The metric for this assertion is in one-step mesh units.
For $G=-\log\int e^{-S_*}dy$ one has
$$
 \big\|\big(G''-A_0+C_0D_0^{-1}C_0^*\big)_{ij}\big\|
                   \le C\epsilon X e^{-c'd(i,j)} .                 \tag{LS}
$$
In using (LS) with output $V$, retained input $u$ and omitted input $u'$,
the negative log of the normalised kernel is
$$
 \Phi_j(V,u)=G_{u'}(V,u)-G_{u,u'}(V).
$$
Thus apply (LS) to both terms, extending the second Hessian by zero in $u$.
The flat comparison is a **difference** of Schur complements.

*Proof.* In the conditional law of $y$ let $L$ be the nonnegative scalar
generator for the Euclidean gradient form. Differentiation under the integral
and the differentiated Poisson equation as in `lem-cov` give
$$
 G''=\mathbb E A-\mathbb E\!\left[C(L+D)^{-1}C^*\right],
$$
where the input to the operator in brackets is constant. Uniform convexity in
$y$ gives the required integrability and spectral gap. For the constant
matrix $D_0$ the same expression with $C_0,D_0$ in place of $C,D$ is exactly
$C_0D_0^{-1}C_0^*$, since $L$ kills constants. In particular no replacement
of the sampling measure by a quadratic law is needed.

Conjugate by multiplication on the site index by $\exp(c'd(\cdot,j))$,
leaving the probability space untouched. It commutes with $L$ and changes
$D_0$ by at most $C c' X$ in operator norm by the exponential row and column
bounds. Both conjugated inverses have norm at most $C/X$ by a Neumann series
at small $c',\epsilon$. Their difference has norm at most $C\epsilon/X$
by the resolvent identity. Expanding the two outside factors $C,C^*$ gives
$C\epsilon X$ for the conjugated difference, proving (LS). $\square$

*Local extension and its normalisation.* The chart scale required here is
$\rho=\lambda^C X^{-1/2}$. In a product chart where the Taylor bounds of
`p-convex` hold, subtract the affine and quadratic Taylor terms, then apply
a smooth coordinate clip to the remainder, equal to the identity to radius
$\rho$ and bounded by $2\rho$. Use this only if the larger product chart is
available. The third derivative bound with summable rows gives a remainder
gradient of size $CX\rho^2$ per coordinate and Hessian rows of size $CX\rho$.
The second derivative of the clip costs $C/\rho$, hence the extended Hessian
error is $CX\rho$ as well. Bounded correction Hessians can be included at
cost $O(1)$, retaining affine terms. This gives the hypothesis of (LS) on a
single such chart. The regular-lift estimates [IV 1792](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1792)
are local, so a common product chart for the whole graded history cannot
simply be inferred from regular plaquettes.

Here is a normalisation argument which also works on average over held data.
Write $\mu$ for the true law in a fibre and $\nu$ for an extended probability
with Poincaré constant $C_P$. On the chart $B$ suppose $d\nu=c_*\,d\mu$
with unknown positive $c_*$, and let $0\le h\le1$ be supported there and
equal to one on $A\subset B$. Then
$$
 \nu(B^c)\mu(A)
   \le C_P \int_{B\setminus A}|\nabla h|^2d\mu .
$$
Indeed $\operatorname{Var}_\nu h\ge\nu(A)\nu(B^c)$ by the independent-pair
formula, and the same unknown factor occurs on the two sides of Poincaré.
If the unnormalised densities agree up to factors $e^{\pm\delta}$ the right
side is multiplied by at most $e^{2\delta}$. For polynomial gradient and
Poincaré bounds, negligible average $\mu(A^c)$ therefore gives negligible
average $\nu(B^c)$, discarding fibres with $\mu(A)<1/2$ by Markov. On $B$
normalise the restrictions, paying only $O(\delta)$ in variation besides the
two outside masses. In the exact case there is no volume factor from a
partition function. This argument requires an inner chart of high probability
under the original normalised law, and a global Poincaré estimate for the
extension. It does not transfer derivatives through variation distance.

*Which kernels occur.* Before any approximation the chain of complete fields
is Markov in reverse order. Its restrictions are a hidden Markov chain.
For $D_j$ as above the replacement of the true conditional kernel by
$\mathcal L(D_j\mid D_{j-1})$ costs at most
$$
 2\inf_{K_j}\mathbb E\big\|
     \mathcal L(D_j\mid V_{j-1})-K_j(D_{j-1},\cdot)\big\|_1
$$
in averaged variation, by conditioning first on the preceding history,
then on $D_{j-1}$. Replace from last to first. Away from the lateral boundary
the $\log^2 k$ buffer fits since $a_{j-1}/a_j=L>1$ and the distance to the
held set is Lipschitz. A lateral margin is needed as well. For the exact joint
history one can also sample the missing levels in reverse with the $D_j$ held
by paying a comparable integrated cost: first retain the draws of the complete
fields, replacing just the marginal of $D_j$ given $V_{j-1}$ by $K_j$ and
leaving the conditional law of the remaining links given both unchanged.
In this modified chain the future retained data depend only on the current
retained data. The desired reverse sampling now follows by ordinary
disintegration. Replacing joint laws costs at most twice the joint error in
integrated conditional variation. Locality of the remaining kernels still
requires the exchange of `p-step` with the indicated pins.

*Scale count.* For a link of $D_j$ at distance $t$ use cell size comparable
to $\max(t,a_j)$. At a given cell size $u$, the admissible $a_j$ lie between
$c u/\lambda$ and $C u$, so there are at most $C(1+\log\lambda)$ levels.
For variations satisfying the graded gauge bound
$|b_e|\le\lambda^C f_{D(e)}(b)$ in the unscaled form, (LS) then gives the
claimed summation of **local** error blocks. In fact sizes assigned in one
step differ by at most $C\lambda$ and $e^{-cd}\le C\lambda^C
\kappa_\sigma(D(e),D(f))$ for step distance $d$. Each cell receives at most
a polynomial in $\lambda$ links. This counts overlapping levels without an
additional factor proportional to the depth.

*Use below.* The normalised kernel used for the retained history is
constructed in `lem-graded-local-law` by comparing differences of
actions on an entire product of small balls. `lem-increment-sum`
identifies its flat part using the stationary noise identity at fixed
class weights. The free projection comparisons after holding both
surfaces in `lem-density` are a separate question.

<a id="est-gap"></a>**The rotation across the gap (`est-gap`, second variation).**
A bound quadratic in the variations applies after subtracting the first variation.
In particular $N(z+c)-N(z)$ contains $DN(z)c$ even on a regular patch. There is an
exact way of cancelling the first derivatives in the angular Hessian. It uses the
full invariant density before subtracting its quadratic part.

*Finite lattice identity.* Work with the negative logarithm $S$ of a positive smooth
density relative to product Haar measure on a link graph. This includes the joint
graph at several levels. A site transformation has to be the same at every occurrence
of a retained site. The conditional kernels before the observation is fixed are
equivariant: the joint densities and their marginals are invariant under simultaneous
changes of frame, by the covariant forward rule and Haar disintegration. Apply the
identity to the joint density and keep the held arguments in it. Fixing the arguments
first would lose the symmetry. An additional Jacobian from a gauge slice has to be
treated separately.

For a Lie algebra field $\xi$ on sites write $L_e$ for the derivative changing
$U_e$ to $\exp(t\xi_{e_-})U_e\exp(-t\xi_{e_+})$, leaving all other links unchanged.
The right translated velocity is
$$
       B_e=\xi_{e_-}-\operatorname{Ad}_{U_e}\xi_{e_+}.
$$
Let $D_f$ be a left multiplication derivative of velocity $b_f$ on a free link,
$D=\sum_f D_f$. Put $b_f=0$ on held links. Choose scalar numbers $0\le\phi_e\le1$,
zero and one respectively on the two held parts. Take them constant on all held
edges incident to the same vertex where $\xi$ is nonzero. At a joined front $\xi$
must vanish where the prescriptions conflict. The path under consideration is
$$
   U_e(t)=\exp(t\phi_e\xi_{e_-})\exp(t b_e)U_e\exp(-t\phi_e\xi_{e_+}).
$$
This represents a path at fixed observations: undo the prescribed site rotations
on the two held parts by a single gauge transformation extended to the free sites.
The value of $S$ is unchanged by that last transformation. Write $H_{ef}$ for the
mixed derivative tensor in separate links, in these translation coordinates, with
the diagonal interpreted by the exponential chart at the current link. Then
$$
\begin{split}
 \frac{d^2}{dt^2} S(U(t))\bigg|_{0}
   ={}&\sum_{e,f}H_{ef}(b_e,b_f)
     +2\sum_{e\ne f}(\phi_e-\phi_f)H_{ef}(B_e,b_f)\\
    &-\tfrac12\sum_{e\ne f}(\phi_e-\phi_f)^2 H_{ef}(B_e,B_f).
                                                        \tag{GW}
\end{split}
$$
Indeed $\sum_e L_e S=0$. Different links commute and $L_f$ commutes with itself,
so $\sum_e L_e L_f S=0$ and the column and row sums of this matrix vanish.
Expand $\phi_e\phi_f$ as
$(\phi_e^2+\phi_f^2-(\phi_e-\phi_f)^2)/2$. For the mixed term the order of the
path gives $2\sum_{e,f}\phi_e D_f L_e S$. Subtract
$2\sum_f\phi_f D_f\sum_e L_e S=0$. Both differences now have zero diagonal,
which removes all derivatives of the angular velocity. At distinct links the
remaining entries are precisely the mixed tensors in (GW). No separate invariance
of the quadratic and higher order pieces was used. This also works for a
normalised invariant one-step density, including its normalising term.

*Comparison on a regular patch.* Let $\mathcal B_q(b,\xi)$ denote the right side
of (GW) with the tensors $H_{ef}$ replaced by the local flat tensors $X q_{ef}$,
**keeping $B_e$ unchanged**. Suppose the one-step tensor estimate in `lem-layers`
holds in the frames used for this comparison:
$$
 \|H_{ef}-X q_{ef}\|\le C\lambda^C\sqrt X\,e^{-c d(e,f)} .
$$
For unscaled link variations the same bound in translated coordinates follows
from a log-coordinate bound on a small chart if the log gradient is
$O(\lambda^C\sqrt X)$: the differential of translation differs from the identity
by $O(\lambda^C X^{-1/2})$ and its second derivative is bounded. Pair frames
must be compatible with the chosen flat tensors. The following estimate requires
only the indicated entry bounds, and can also be used with separately transported
tensors. Define $w_e=\sum_f e^{-c d(e,f)}|\phi_e-\phi_f|^2$. Then
$$
 \left|\left.\frac{d^2}{dt^2}S(U(t))\right|_{t=0}-\mathcal B_q(b,\xi)\right|
 \ \le\ C\lambda^C\sqrt X\left(\sum_e|b_e|^2+\sum_e w_e|B_e|^2\right).
                                                        \tag{GE}
$$
Here the absolute value is of the difference. Apply $2uv\le u^2+v^2$ to the
mixed term, and use symmetry and summability in the other two. Equivalently use
the off-diagonal formula before summation to retain the individual spatial blocks.
The corresponding finite increment is obtained by integrating (GW) with weight
$1-t$ and **adding** $S(U(t))'|_{t=0}$. At time $t$ the free velocities are
$\operatorname{Ad}_{\exp(t\phi_e\xi_{e_-})} b_e$, since the two rotations at a given
site on this link commute. The comparison is valid along the path only where the
tensor bounds hold.

*Size of the angular error.* In a common regular frame on a patch of diameter
$\lambda^C$ meshes,
$$
 |B_e|\le |\xi_{e_-}-\xi_{e_+}|+C\lambda^CX^{-1/2}|\xi_{e_+}|.
$$
For constant $\xi$ the leading velocity is $[\xi,\log U_e]$ with error
$O(\lambda^CX^{-1}|\xi|)$. The factor $X^{-1/2}$ in the velocity, rather than
a small bound on $\phi$ itself, is what is needed. If the site field is
specified in another frame, its difference in this display must be computed
after that change of frame.

For clarity, on the flat part of the gap choose $\phi$ varying only where
$|x|\le C(|t|+g)$, equal to the respective constants within distance $cg$ of
either held edge at low heights, with transition at distance comparable to
$e=\max(g,|x|,|t|)$ from the observed set. Here $x$ is the spatial normal to the
opening and $t$ the time coordinate. For example use a smooth step in
$x/\sqrt{t^2+g^2}$ with the change confined to the middle quarter of its range.
In a transition patch at scale $e$ the retained meshes have spacing at least
$c e/\lambda$. On finer meshes the exponential weight to the transition gives
a summable tail: at spacing $a_j\ll e/\lambda$ the distance is at least
$ce/a_j$ mesh units, and the number of links in an $e$ box is $O((e/a_j)^4)$.
Equivalently one can discard pairs beyond $(\log k)^2$ steps at negligible
cost for bounded chart coordinates on a polynomial region. Coarser meshes
are counted at their own spacing, using the larger of that spacing and $e$.

Extend $\theta$ by smooth spatial averages on the scale of the patch, with
bounded overlaps, using the same site value on all levels. For a dyadic scale
$e$ the squared suprema of the averages on $e$-patches sum to at most
$Ce^{-2}\|\theta\|_2^2$ by Cauchy-Schwarz. Differences over distances at most
$Ce$ have squared suprema summing to at most $C\|\nabla\theta\|_2^2$ by the same
argument for the derivatives (differentiate the scaled average as well).
The extension scale at a shared site is fixed by its physical position. For a
link longer than the averaging scale at its endpoint, charge its endpoint to
the smaller scale for the value bound. For the difference bound telescope the
averages at doubled scales up to the link length and use Cauchy-Schwarz over the
$O(\log k)$ scales. Each smaller patch enters only polynomially in $\lambda$
many of these comparisons by the mesh count. Thus, on such patches, the angular
part of (GE) costs at most
$$
 C\lambda^CX^{-1/2}
   \left(g^{-2}\|\theta\|_2^2+X\|\nabla\theta\|_2^2\right).
$$
For a front one must also respect the held-vertex constraint above. The free
part of (GE) has the same desired order if the gauge estimate
$X\sum_e |b_e|^2\le C\lambda^C\mathcal Q(b,b)$ holds for the graded variables.
The algebraic bound (GE) itself requires neither a front extension nor this
gauge estimate.

*What the calculation establishes.* For a constant angle the angular part of
$\mathcal B_q$ is the second derivative of the quadratic form with the individual
logs conjugated by $\exp(t\phi_e\xi)$, to the stated order. Indeed the colour
scalar pair contributes
$-\tfrac12 X q_{ef}(\phi_e-\phi_f)^2
\langle[\xi,z_e],[\xi,z_f]\rangle$ when the form is written with the factor
$1/2$ and ordered pairs. For a variable angle the $\xi_{e_-}-\xi_{e_+}$ terms
in (GW) must be retained. In particular the mixed block with $b$ survives.
Identifying the form **after** eliminating the free links, and obtaining a
single set of coordinates for the joint convexity assertion, are additional
steps. A small error relative to (GW) does not itself prove `est-graded`.

<a id="lem-frame-window"></a>**A probability bound available before estimating
the angular Hessian.** For the measured relative frame there is a way to
localise without concluding a probability bound from a minimum of an action.
Use the [first spatial bridge](../Archive/06-Spatial-reconstruction/YM4_Spatial_Bridge.md#a-first-less-accurate-bridge)
on a patch with the stated room for both banks. Take the index $k$ with
$g/a_k\asymp(\log k)^2$ and use $B\asymp k^\gamma$ for the bridge, with the
spatial reconstruction exponent sufficiently small compared with $\gamma$.
Use the retained finest spatial links $V_m$ as starting data. The initial
error of the spatial recursion is zero modulo the initial site frames. The
comparison uses the same intermediate forward history from $m$ down to $k$:
the local sum and chord bounds apply to this segment of the original Wilson
law, without restarting with a new bare action. The final truncated jump in the
spatial reconstruction can be taken at the fine end. Use the two patches at
distance at least $C_0g$ from the opening, leaving lateral margins for all
paths. If such patches are unavailable this argument gives no conclusion there.

Let $P$ be the level-$k$ joining transport in the bridge and $U_\pm$ the
comparison frames at its endpoints. Use the same auxiliary variables $\zeta$
as the spatial reconstruction. The statistic being estimated is
$$
              H=U_-^{-1}\operatorname{Ad}_P U_+ .
$$
It is not the untransported matrix of a raw joining link. The comparison frames
use the nested paths from the spatial reconstruction. At each level their
required sites are within a bounded number of meshes of the observed row.
The joining path at level $k$ also lies in $D_k$, since its crossing can be
chosen at distance $O(g)$ from the observed row and $\lambda a_k\gg g$.
Thus $H$ can be read from the retained history and $\zeta$. The estimator
$\widehat H$ uses only $\mathsf W_N$ and $\zeta$.

More explicitly the normalised matrix of matched products at the true
readings differs in $L^p$ from the relative rotation by $O_p(B^{-1/6})$
up to the small errors in the moment recursion (2) of that bridge,
using $\lfloor B^{1/3}\rfloor$ pairs. Replacing the two factors by the
measured ones costs, by (3) there and Hölder,
$C_p(B^{3/40} k^{\delta_1/10} B^{-1/4}+k^{-c_2})$, where $\delta_1$
is the spatial exponent. With $\gamma$ small and $\delta_1\ll\gamma$
this is $O_p(B^{-1/8})$. Projection onto the compact adjoint group costs
at most a factor two. Hence for each fixed even $p$ the error in $L^p$
is at most $C_p B^{-1/8}$. The comparison here is in the adjoint group.
No estimate of a lift through the centre is needed.

For a polynomial number of eligible patches the event $A$ that every error
is at most $B^{-1/16}$ has negligible complement by taking $p$ sufficiently
large before each probability estimate. In particular, if
$\mathcal D=(\mathsf W_N,\zeta)$, then for every $q$
$$
 \mathbb P\big(\mathbb P(A^c\mid\mathcal D)>k^{-q}\big)
           \le k^q\mathbb P(A^c).
$$
This is a bound for the original normalised conditional laws off negligible
data. For a second draw with the same $\mathcal D$, both transported frames
are consequently within $2B^{-1/16}$ of one another with the same type of
bound. On this event $\widehat H^{-1}H$ has a unique logarithm in a fixed
identity chart of the adjoint group. This gives a chart for these specific
frame statistics. It does not identify the averaged linear transports in
`lem-slit` with those logarithms, supply their Jacobian or estimate their
conditional second derivatives. Those identifications are needed to use
this localisation in `est-graded`.

*Fitting the draws into the finest layer.* There is a range issue in applying
`p-sample` directly: $k^{60}a_m$ need not fit inside $\lambda a_m$. On a
polynomial-sized region at fixed compatible period the shorter version of
`lem-sampler-cut` suffices. Here are the choices for the use in this argument.
Keep every finest link within $C(\log k)^3a_m$ of the microscopic observations
in $\mathsf W_N$, taking $A>3$ in $\lambda=(\log k)^A$ with spare room. At
level $j\ge m$ up to the first $a_m/a_j\ge k^{160}$, or until the cutoff if
sooner, take the reverse margins, in step units, of order
$$
                (\log k)^2(a_m/a_j)^{1/2}.
$$
The number of sites in the enlarged local comparisons is polynomial in $k$
and $j=m+O(\log k)$. In the
[one-step exchange](../Archive/04-Wilson-RG/YM4_Packet_Suppression.md#local-comparison-down-to-the-reached-grid)
the dependence of the truncation and integrated-band errors on the margin
$l$ is $k^{C''}e^{-c l}$: the first uses the exponential rows and the second
the weighted inverse bound of `p-convex`. Thus the smallest margin already
gives negligible error. In doing this keep the original large radius in
`p-mandatory` and exclude defects on the enlarged polynomial box by
`p-sparse`. Only ordinary terms and the chord centres are shortened.
Apply the conditional exchange to the block coordinates in sampling order,
including earlier coordinates within the margin in the common data. A fixed
number of colours suffices as in `p-sample`. The errors are averaged under
the original marginals by replacing the last draw first. The physical ranges
sum to $O((\log k)^2 a_m)$ by the geometric ratio. For larger $j$ use the
original $j^{60}$ ranges and errors of `p-sample`. Their total range from
this switch is at most $C k^{-20}a_m$, and the errors sum uniformly in the
remaining depth. The same allocation for the local forward history works by
`p-forward`, since the polynomial counts times the exponential of the
negative margin are summable.

Consequently the observed links at the row can be drawn from this part of
$D_m$ and their local seeds, to negligible joint variation, and the posterior
seed argument in `lem-sampler-cut` uses only a further $O((\log k)^2a_m)$
enlargement. If the retained graph ends at a lateral boundary, include that
margin there too. This handles the finest-stage draws. It does not identify
the density of the preceding retained levels.

*Status of the larger-ring argument.* The target is negligible excess
$\mathcal E_\delta(I,E\mid T)$ at $\delta=b^{-\kappa}$ for $\kappa<2$,
$r_0=k^Cg\le r\le k^{C'}g$. The following passages have to be distinguished.

* The comparison with $\mathsf W_N$ held needs the joint estimate `est-graded`.
  The constant-rotation calculation `lem-mean` and the second variation (GW)
  apply at different stages. Their combination does not yet supply a
  uniformly controlled angular Schur complement. The chart near the identity
  must be separated from other angular values before using convexity: a
  strictly positive second derivative along every translate of a nontrivial
  periodic one-parameter subgroup is impossible by integration over a period.
  A centre change is invisible to `lem-centre-record` in its stated setting.
  It does not render arbitrary full reached endpoint records independent.
* For the block-density calculation the free projection bounds and lifting
  estimates in `lem-density` must hold on the graded graph, with both
  surfaces pinned as well as without those pins. The angular direction is
  not present in the half-space homotopy `lem-gauge`. The number of
  variables in an aggregated cell at the gap must also be accounted for.
* To remove a remote cut, the following is the normalised comparison one
  can use. Suppose regular exterior values $e',e''$ can be joined in the
  chart by a path of trace length at most $\lambda^C k^{3c/2}$ and the
  mixed derivative bound along it is at most $\lambda^C k^{-sc}$.
  Then the log ratio of the two conditional inner densities has Lipschitz
  constant $d\le\lambda^C k^{-(s-3/2)c}$. If the two laws have uniform
  logarithmic Sobolev constants, its fluctuations under either are
  subgaussian at scale $d$ and its mean has absolute value at most $C d^2$.
  For the latter apply the exponential moment bound to the centred log
  ratio at parameter $1$ or $-1$, using normalisation. Thus the two laws
  differ by relative $O(d\log k+d^2)$ outside negligible mass. This can
  be averaged by convexity of excess. The path length and the mixed
  derivative along the path need proof: counting just the coarsest
  variables does not by itself separate the finer variables retained
  near the row.

*Count for the raw cover.* At distance $s$ from the opening use side
$b^{-C_1}\max(s,g)$ and stop the smaller arms at a small fixed multiple
of $\max(s,g)$. Use a cover of the retained record just described, with
the inner margin allowed in the proof of (AC). The number of boxes of
side $\max(s,g)$ touching the row in the region of side $k^{C'}g$ is
$O((k^{C'}g/\max(s,g))^2)$ at a dyadic distance $s\ge g$, with the same
bound at $g$ for the last strip. This uses the two tangential dimensions
of the opening. If the smaller-interval bounds hold at each prefix, the
sum of squared tolerances is at most
$C k^{2C'} b^{C_0-C_1\gamma}$ with $\gamma>0$ as in `lem-rectangular-count`.
The geometric sum over distances costs a constant. Choose $C_1$ after
$C'$ and then $M>C_1$ with slack for the finest margin. This avoids
having to fill the entire opening in this range. It does require adding
the small collar on the unobserved side of the edge as well. The uniform
prefix assertion is the unresolved part of `lem-thick`.

*Still larger radii.* To use the ordinary reached comparison when
$r\ge k^{C'}g$, one needs $a_i\gg g$ and $u=b^{-C_2}r\ge r_0$.
For $b=k^\delta$ this requires $C'\ge C+\delta C_2$ with room for the
matching region. If a cover uses only $O((br/u)^2)$ cells at the gap
and they have $C_2-O(1)$ usable smaller rings at exponent $\kappa>1$,
their squared tolerances sum to $O(b^{2+2C_2-2\kappa(C_2-O(1))})$.
The other row cells require the three-dimensional count in `lem-whole-collar`.
For the remote-cut argument at radius $k^c r$ the graded box must extend
to at least $k^{C'+c}g$ at the top of this range. Its cover count must
use this enlarged exponent. These counts do not establish the input
estimates or compatibility of the other choices of powers.

*(K).* For the near cells $N_j\ge C_1-C$ and for the sheet $N_j\ge 2C_1-C$ suffice when
$\kappa>1$ and $C_1$ is large. Indeed the sum of squares is at most
$C(b^{2C_1-2\kappa(C_1-C)}+b^{4C_1-2\kappa(2C_1-C)})$. A single count at spacing $u$
does not cover the sheet. For a one-dimensional edge the same calculation with both counts
halved in the exponent requires $\kappa>1/2$. These comparisons require the indicated numbers
of usable rings, or the corresponding bounds with the products of their individual tolerances.

<a id="lem-cond"></a>**Lemma `lem-cond` (one level, given the outside).** Let $D$ be a ball of radius
$R=b^Ca_i$, and let $b^{C'}\le X_i^{1/100}$ for a large $C'$ depending on $C$. Let the links of $V_i$ be held
outside $D$ and on a set $H$ of links in $D$. Suppose that

* there is no bad plaquette of $V_i$ outside $D$ within distance $k^{30}a_i$,
* the held links have an extension to $D$ whose plaquettes within distance $R$ of $D$ are at most $(\log
  k)^CX_i^{-1/2}$,
* every closed path of links in $D$, and every path between held links, can be deformed into the held links,
* $|\bar F_z|\le\frac12(\log k)^B$, where $\bar F_z$ is the mean of the scaled curvature at $z$ in the
  Gaussian field with the flat action and the same held links.

Then, given the held links, the scaled curvature satisfies $|F_z|>(\log k)^B$ with probability at most
$C\exp(-c(\log k)^{2B})$.

*Proof.* Let $n\le Cb^{4C}$ be the number of free links.

*Large plaquettes.* The extension has an action of at most $n(\log k)^{2C}$. The same holds for links within
$X_i^{-1/2}$ of it. The other terms of the density contribute at most $Cn$. So the integral over the free
links is at least $\exp(-Cn(\log k)^{2C}-Cn\log X_i)$. Let $\epsilon_0=b^{C'}X_i^{-1/2}$. Fields with a
plaquette between $\epsilon_0$ and the threshold of a bad one have an action of at least $cb^{2C'}$. A bad
plaquette has the price $e^{-\lambda X_i}$, and the sum over the labels is at most $e^{Cn}$, as in the proof
of `p-bad`. For $C'>2C+1$ the probability of these fields is at most $\exp(-cb^{2C'})$. This is smaller than
every power of $k$.

*The other fields.* All plaquettes are at most $\epsilon_0$. By the second hypothesis there is a gauge,
trivial on the sites of the held links after these have been brought into a small gauge with the extension, in
which all links are $e^a$ with $|a|\le Cn\epsilon_0$. The action is $\frac12X_i(a,Qa)$ up to
$CX_in(n\epsilon_0)^3\le b^{C''}X_i^{-1/2}$. The regular corrections have bounded first derivatives, so they
vary by at most $Cn^2\epsilon_0$. By the first hypothesis the coefficients of failures outside depend on the
links in $D$ only up to $e^{-ck^{24}}$, by `p-mandatory`. Without this hypothesis they could matter, since
such a coefficient may be as small as $e^{-Ck^{13}}$. Other records that reach beyond the distance $R$ cost
$e^{-cR/a_i}$. The Haar
measure and the determinant of the gauge are constant up to a factor $1+Cn^2\epsilon_0$. So up to a factor
between
$\frac12$ and $2$ the law of the gauge invariant functions is the Gaussian one, restricted to a set of
probability at least $\frac12$. The scaled curvature is its linear part up to $Cn^2\epsilon_0^2X_i^{1/2}\le1$.

*Gaussian bound.* Under the Gaussian law the curvature at $z$ has the mean $\bar F_z$ and a variance that is
at most the one without held links, which is bounded. $\square$

*The mean without $H$.* Then $\bar F_z$ is an average of the curvature in a collar of width $R$ with weights
$|w|\le CR^{-4}$, $|\nabla w|\le CR^{-5}$ in units of $a_i$. If there are no flags in the collar at the levels
between $i$ and that of mesh $R$, [the bound of averaged
plaquettes](../Archive/04-Wilson-RG/YM4_RG_Curvature.md#averaged-plaquettes-without-subtraction) gives $|\bar F_z|\le(\log k)^Cb^{-C}$. So the hypothesis holds.

*The coarser level is needed.* An earlier version asked for no flags at the level $i$ only. This is false: a
constant curvature slightly below the threshold gives no flag in the collar, and a flag at $z$ with
probability about one half. At the coarser level such a field is a flag.

*With the coarser field instead of the outside.* The same proof applies if a coarser field $V_{i_0}$ with
$a_{i_0}\le b^Ca_i$ is given near $D$, without flags. The density of $V_i$ then has an additional quadratic
term from the last noises, and the mean $\bar F_z$ is determined by $V_{i_0}$ and the held links.
The passage from the microscopic exterior to the links of $V_i$ still requires the conditional
comparison discussed in `lem-local`.

<a id="lem-flag"></a>**Lemma `lem-flag` (flags of the data when cells are added).** Let the data
$T^{(0)}\subset T^{(1)}\subset\dots$ arise in the recursion of `prop-rings`, where the cells of the $m$th step
have side $u_m$ and lie on a surface of radius at most $b^{C_1}u_m$. For $z$ at the level $i$ let
$m_z(T^{(m)})$ be the number of steps up to $m$ in which a cell within
distance $R=b^Ca_i$ of $z$ was added. Let $z$ be a flag of $T^{(m)}$ if
$$
  |\bar F_z(T^{(m)})|>\tfrac14(\log k)^B\Big(1+\frac{m_z(T^{(m)})}{C_2}\Big).
$$
For a suitable constant $C_2$ and all rings in whose own levels $z$ occurs, $m_z\le C_2$. So if $z$ is not a
flag, the hypothesis of `lem-cond` holds. The first hypothesis of `lem-perc` holds for these flags with
$p'\le\exp(-c(\log k)^{2B})$.

*Proof.* *The number of steps.* Let $z$ occur in the own levels of a ring of a later step. Its radius is at
least $a_i$, so $u_m\ge a_i$ for the earlier steps. Cells with $u_m\ge R$ that come within $R$ of $z$ are
disjoint and have bounded geometry. So there are at most $C$ of them. For $a_i\le u_m\le R$ use that the sides
decrease by at least a factor
$b$ in each step. So there are at most $C+1$ such steps.

*One step.* The mean $\bar F_z(T)$ is the conditional mean of $F_z$ in the Gaussian field, given the links of
$T$ near $z$. When cells are added, it changes by a Gaussian variable with a variance of at most that of
$F_z$, which is bounded. By the proof of `lem-cond` the true law of the added links at level $i$, given $T$
and the field outside or the coarser
field without flags, is Gaussian up to a factor two, off an event smaller than every power of $k$. Its mean
differs from that of the Gaussian field given $T$ by the influence of the outside, which is small. So the
change exceeds $\frac1{4C_2}(\log k)^B$ with probability at most $\exp(-c(\log k)^{2B})$. There are at most
$k^C$ partial sums in one step. $\square$

For the initial data $T^{(0)}=\mathcal Y_k$ the event $|\bar F_z|>\frac14(\log k)^B$ has probability at most
$\exp(-c(\log k)^{2B})$ for the same reason. *Restriction.* The proof uses the law given the links of $V_i$
near the row, if these are regular. They are not part of $T$, and their regularity given $(T,e)$ is
`est-near`, which is open.

*Check in the free field.* Next to the known row $\kappa=2$. At the edge of the tube the field is singular
like the inverse square root of the distance, so $\kappa=\frac32$. Both are larger than one. In an abelian
theory hypothesis 2 of `lem-bulk` fails at the tube,
since the bridge does not give the relative rotation.

<a id="lem-bulk"></a>**Lemma `lem-bulk` (the bulk part, given anything outside).** Let $i$ be a level with
$r/a_i=b^{C}$ and $b^{C'}\le X_i^{1/100}$ as in `lem-cond`. Let $a$ consist of links of $V_i$ within distance
$r$ of a point of the row, up to gauge. Let $N$ be the links of $V_i$ that are held:
those in the known near cells and in the sheet, and those within a height $h_0$ of the known row. Let
$\mathcal O$ be the links of $V_i$ at distance more than $\frac12br$. Suppose that

1. the held links and $\mathcal O$ have no flags at the levels between $i$ and that of mesh $br$, and the
  topological hypothesis of `lem-cond` holds once one path $P$ across the tube is added to the held links,
2. there are functions $\widehat M$ of $T$ such that $|M-O\widehat M|\le b^{-2}$ for some common rotation $O$.
  Here $M$ is the mean of the Gaussian field at $a$ for the held links $N$ and $P$, without the influence of
  $\mathcal O$, in the energy norm.

Let $\nu_T$ be the law of $a$ up to gauge in the Gaussian field with the mean $\widehat M$. Then, for all
values of $N,P,\mathcal O$ that satisfy 1 and 2, the density of the conditional law of $a$ given
$(N,P,\mathcal O)$ relative to $\nu_T$ is within $b^{-\kappa}$ of one, off a set of probability $k^{-q}$ for
both laws. Here $\kappa$ is any
exponent for which the energy of a free field in the ball of radius $r$ is at most $Cb^{-2\kappa-\rho}$ times
the one in the ball of radius $br$, with the held links at zero. By `lem-slope` and `lem-edge` this is every
$\kappa<2$ next to the row and every $\kappa<\frac32$ at an edge of the tube.

*Proof.* By the proof of `lem-cond` the conditional law of the gauge invariant functions is Gaussian up to a
factor $1+O(b^{C''}X_i^{-1/2})$, off an event smaller than every power of $k$. Its covariance does not depend
on the values of the held links. Its mean is $M+m$, where $m$ comes from $\mathcal O$. The field of $m$ solves
the free
equations within distance $\frac12br$, and vanishes on the held links. Since there are no flags at the coarser
levels, its curvature is at most $(\log k)^C(a_i/br)^2$ at distance $br/2$, so its energy there is at most
$(\log k)^C$. Its energy in the ball of radius $r$ is at most $b^{-2\kappa-\rho/2}$. After the rotation $O$,
which does not change
the class of $a$ up to gauge, the mean differs from $\widehat M$ by a vector of energy norm $\delta\le
b^{-2}+b^{-\kappa-\rho/4}$. Two Gaussian laws with the same covariance and means at the distance $\delta$ have
the density $\exp(\delta\xi-\frac12\delta^2)$ with a standard normal variable $\xi$. Off an event of
probability $k^{-q}$, $|\xi|\le C(q\log k)^{1/2}$.
Averaging over gauges does not increase the distance of the density from one, up to probabilities $k^{-q/2}$.
$\square$

*Use in (B).* If the bulk law given a prefix and its held variables is the kernel above,
then for either prefix law its excess against $\nu_T$ is at most twice the failure probability
of 1 or 2 plus $Ck^{-q}$, by convexity. Use strict exponent slack to reach the tolerance
$\delta/32$. The reference may depend on the prefix but must be common to the two laws.
One must justify the conditional kernel representation when the observations are at finer
levels. This is separate from regularity of the held variables.

<a id="lem-pair"></a>**Lemma `lem-pair` (conditional fluctuation estimate away from the tube).**
Fix $T$ including the known near cells and sheet, and a common frame. Write $P,Q$ as above.
The mean $M$ has a known part and contributions $M_l(Q_l)$ of row cells of side $h=h_0a_i$.
Take $\kappa>3/2$, $R=br/h$, $V=v/h$. The following argument specifies where the bounds
on the reached field enter. It uses deterministic envelopes, with a loss that is harmless
when $V$ is a sufficiently large power of $b$.

*Cell sizes.* Suppose on the regular event $G$ the directional estimate for a unit vector $f$
of the bulk energy space is
$$
 |\langle M_l,f\rangle|\le C(\log k)^C(h/d_l)^2 e_l(f),\qquad e_l(f)\le1 ,
$$
where $d_l\ge cv$ is the physical distance to $a$. This is the estimate required from the
curvature of the unit-energy minimiser at distance $d_l$ and the curvature averages up to
mesh $h$. It must hold for every direction on the same regular event. Set
$m_l=C'(\log k)^C V^{-2}$ and project **each contribution separately** onto the ball
of radius $m_l$, giving $Y_l$. The sum $Y$ including the known part agrees with $M$ on $G$.
Since there are at most $CR^3$ cells,
$$
 \sum m_l^2\le C(\log k)^C(R/V)^3/V,\qquad
 \sum m_l\le C(\log k)^C(R/V)^2 R .
$$
This avoids interchanging a sum over cells and a supremum over directions. Put
$\widehat M(T)=P Y$. A global multiplier $1_G$ would destroy the cell dependence used below.

*How to use the exceptional densities.* Consider a chain of $n$ intervening shells at a fixed
prefix, with $n$ bounded. Let $\mu_i$ denote the reference marginals and let $w_i(x,y)$ be
the density joining successive states relative to their product. Assume the child excess bound
at regular $y$ with tolerance $\delta$ and allowance $t_i=2\tau_i$. Write
$$
 w_i-1=g_i+h_i,\qquad g_i=\operatorname{clip}_{[-\delta,\delta]}(w_i-1).
$$
Both integrals of $|h_i|$, in either argument against its marginal with the other fixed,
are at most two, since $|h_i|\le|w_i-1|$. The integral in $x$ is at most $t_i$ for regular $y$.

The centred endpoint density is the composition of the $w_i-1$ against the intermediate
marginals. Restrict the integral to regular intermediate states and a regular terminal value.
In the expansion, if all indices carrying $h_i$ lie in an interval of at most $d$ consecutive
indices and $n>d$, the term is bounded pointwise by $2^n\delta^{n-d}$.
Indeed keep one $g_i$ as a bounded kernel and integrate outwards on both sides, using the
two marginal bounds. In particular an exceptional factor right next to the observed cell
does not require a pointwise estimate. All other terms have $L^1$ norm in the incoming cell
at most $2^n t_i t_j$ for some $|i-j|\ge d$, by successive integration from the inside.
Choose $d$ large enough that these pairs have disjoint fine regions, if the geometry permits.
For $n\le d$ use the trivial $L^1$ bound two for the whole centred density, or handle nearby
cells by boundedness of $Y_l$.

For the omitted irregular states the absolute integral is dominated by the composition of
$w_i+1$. Expand this product. Each factor one restarts the chain from its marginal.
Thus when averaged over the terminal marginal, the omitted mass is at most $2^n$ times
the sum of the marginal flag probabilities. At a fixed regular endpoint the same bound uses
the sum of marginal and endpoint-conditioned probabilities, since a shell is drawn either
from its marginal or along the chain from that endpoint. Denote the resulting total
$L^1$ allowance, including the separated products above, by $J$. We have proved a bounded
part of size $C_n b^{d\kappa}b^{-n\kappa}$ and an integrated remainder at most $J$ for $n>d$.

*Pairs.* Reveal cells in order under $Q$ and fix a prefix before $Q_j$. Use chains around
$Q_j,Q_l$ out to a fixed fraction of their separation $D_{jl}h$, with the prefix **and $e$**
in the reference conditioning. Assume the cell kernels factor given the two outer shells.
The centred joint density of the cells is the integral of the product of the two centred
cell kernels against the joint shell law, because each linear term integrates to zero.
Keep the two bounded parts. For an omitted term integrate first in the other cell, using
its centred norm at most two or its bounded part. This gives a pointwise part bounded by
$C b^{C_*}(1+D_{jl})^{-2\kappa}$ and integrated remainder at most $C b^{C_*}(J_j+J_l)$,
where each chain has $\log_b D_{jl}-O(1)$ rings. For short chains increase $C_*$ and
use the direct bound $2m_l$ on the change of conditional mean. The exponent $C_*$ depends
on the lost rings and $d$, independently of the power chosen for $V$.

*Fluctuations.* Let $D_j$ be the Doob differences of $Y$ under $Q$. Integrate the joint
density bound against $Y_l$. By the triangle inequality, with
$$
 L_j=C b^{C_*}\sum_l (1+D_{jl})^{-2\kappa}m_l,\qquad D_{jj}=0 ,
$$
the expectation of $(\|D_j\|-L_j)_+$ is bounded by the sum over distant $l$ of
$C b^{C_*}m_l\,\mathbb E_Q(J_j+J_l)$ for the corresponding chains. This uses the integrated
remainder under the prefix law, without claiming a pointwise bound on $D_j$. Write $U$ for
the sum of these bounds over $j$. Since $2\kappa>3$, the distance kernel has bounded row and
column sums on the three-dimensional array. Hence
$\sum L_j^2\le C b^{2C_*}\sum m_l^2$.

Project $D_j$ onto the ball of radius $L_j$ and subtract the conditional mean of the
projection given the preceding prefix. These new differences have norm at most $2L_j$.
Their sum differs from $Y-QY$ in mean norm by at most $2U$. For clarity, for any
mean-zero Hilbert increment $D$ bounded by $a$ conditionally on the past, the function
$F(x)=\cosh(\lambda\|x\|)$ satisfies $\nabla^2 F\le\lambda^2 F\,{\rm Id}$.
Along the segment $x+tD$, conditional expectation therefore gives $f''(t)\le
\lambda^2a^2 f(t)$ with $f'(0)=0$, so $f(1)\le f(0)\cosh(\lambda a)$.
Iterate and optimise in $\lambda$. For $s>0$ this proves
$$
 Q(\|Y-QY\|>2s)\le2\exp[-s^2/(8\sum L_j^2)]+2U/s .
$$

*Mean.* Use one chain of $\log_b R-O(1)$ rings from each cell to the outside, now under
$P$ with the endpoint fixed at $e$. With the corresponding allowances $J_l^e$,
$$
 \|QY-PY\|\le C b^{C_*}R^{-\kappa}\sum_l m_l+\sum_l m_l J_l^e .
$$
Take $s=b^{-2}/4$. With $R/V=br/v$ fixed as a power of $b$, the first term is at most
$s$ and the exponential is smaller than every inverse power of $k$ for $V$ sufficiently
large, provided the lost number of rings is bounded independently of that choice.
Therefore $Q(\|M-\widehat M(T)\|>b^{-2})$ is bounded by
$$
 Q(G^c)+2\exp[-s^2/(8\sum L_j^2)]+(2U+\sum_l m_l J_l^e)/s .
$$
The same proof under $P$ omits the mean comparison. $\square$

*Scope.* To obtain (B), the separated products in this proof must be covered by the
disjoint pairs in $S$ and `lem-perc` for these prefixes, and the irregular-state probabilities
must be controlled under the indicated laws. Then polynomial factors from the finite arrays
can be included in $B_0^2$ and the initial failure probabilities chosen correspondingly smaller.
Concentric annuli at separated radii are geometrically disjoint, but their weights can use
observations throughout nested balls. Disjointness of those finer dependencies has not been
established. Nor does the argument establish the directional estimate on $G$.

*An earlier proof was wrong.* It divided the cells into classes of separated cells and used Azuma's inequality
in each class. With the correct size of $M_l$ the two conditions on the separation contradict each other. The
exponent $2\kappa$ for pairs is needed.

<a id="lem-rotation"></a>**Lemma `lem-rotation` (hypothesis 2 at the tube).** If the ball meets the tube,
`lem-pair` holds for the parts of $M$ on the two sides, each in its own frame. Let $h$ be the rotation between
the frames along a path across the tube in a cell $Q_0$. By (4) of
[the spatial bridge](../Archive/06-Spatial-reconstruction/YM4_Spatial_Bridge.md#a-first-less-accurate-bridge) there is a function $\widehat h$ of the known links with $\mathbb P(|h-\widehat h|>b^{-C})\le k^{-q}$ for every $q$. Call the cell a flag of $T$ if $\mathbb P(|h-\widehat h|>b^{-C}\mid T)>\lambda_m$, where $m=m_z(T)$ is as in `lem-flag`, and
$\lambda_{m+1}=\lambda_m^{1/2}$. Then these flags satisfy the first hypothesis of `lem-perc` with
$p'=\lambda_0^{1/2^{C_2+1}}$, and if $T$ has no such flag, $|h-\widehat h|\le b^{-C}$ given $(T,e)$ up to a
probability $C\lambda_{C_2}+C\pi$, where $\pi$ is the sum of the weights of the children at $Q_0$.

*Proof.* Given $T$, the mean of $\mathbb P(\cdot\mid T')$ is $\mathbb P(\cdot\mid T)\le\lambda_m$. By Markov's
inequality it exceeds $\lambda_{m+1}$ with probability at most $\lambda_m^{1/2}$. There are at most $C_2$
steps near $Q_0$. Given the outside $e$ or a coarser field, the density of the law of the cell relative to its
law given $T$ is at most two up to a
probability $C\pi$, by the children at $Q_0$. $\square$

With $q$ large all $\lambda_m$ are less than any given power of $k$. In the last statement $\pi$ enters in the
first power. So a bad child at $Q_0$ would spoil the ring. To avoid this use paths at two places with disjoint
children. The flux between them is small, so one of them is enough.

*Cells near an edge.* `lem-pair` asks for $\kappa>\frac32$, and `lem-edge` gives only $\kappa<\frac32$ for rings
that meet an edge. This is enough, and here only $\kappa\ge1$ is used. Take $h_0a_i$ as the unit of length,
and let $\delta_l$ be the distance of
$Q_l$ from the edge. Up to small powers the rings about $Q_l$ up to the radius $d\ge\delta_l$ give
$\delta_l^{-2}(\delta_l/d)=(\delta_ld)^{-1}$. At a distance
$d$ from $Q_j$ there are at most $Cd\delta^2$ cells with $\delta_l\sim\delta\le d$. So the sum of their
influences is at most $Cd\delta^2(\delta d)^{-1}(\delta_jd)^{-1}=C\delta/(\delta_jd)\le C$. The sum over
dyadic $\delta$ and $d$ costs $(\log k)^2$ and small powers. For $e$ at the distance $R=br/(h_0a_i)$ the sum
is at most
$C\sum_\delta R\delta^2\cdot R^{-2}\cdot(\delta R)^{-1}\le CR^{-1}$.

<a id="lem-slope"></a>**Lemma `lem-slope` (free field next to a sloped surface).** For $\epsilon>0$ there are
$\Lambda_0>0$ and $C$ with the following property. Let $\varphi\ge0$ be a function on the row with Lipschitz
constant $\Lambda\le\Lambda_0$, and $z$ a point on its graph. Let $F=dA$ satisfy $d^*F=0$ above the graph in
the ball $B_h(z)$, with
$A$ tangentially zero on the graph. Then $\int_{B_r(z)}|F|^2\le C(r/h)^{4-\epsilon}\int_{B_h(z)}|F|^2$ for
$r\le h$. So $\kappa\ge2-\epsilon/2$ at all scales.

*Proof.* The map $t\mapsto t-\varphi(x)$ takes the region to a half space. The pullback $A'$ has $F'=dA'$ and
zero tangential part for $t=0$, and it satisfies $d^*(\mathsf GF')=0$ with $|\mathsf G-1|\le C\Lambda$ at
every point. In a half ball $B$ of radius $s$ let $F^0=dA^0$ be the minimiser of $\int|F|^2$ with the same
tangential
values on the whole boundary. Then $F'-F^0=dw$ with $w$ tangentially zero on the boundary, and
$$
  \int_B|F'-F^0|^2=\int_B\langle(1-\mathsf G)F',dw\rangle\le C\Lambda\|F'\|\,\|F'-F^0\| .
$$
After a reflection the components of $F^0$ are harmonic. So $\int_{B_{\theta s}}|F^0|^2\le
C\theta^4\int_B|F'|^2$, and $\int_{B_{\theta s}}|F'|^2\le(C\theta^4+C\Lambda^2)\int_B|F'|^2$. Choose $\theta$
with $C\theta^4\le\frac12\theta^{4-\epsilon}$, then $\Lambda_0$ small, and iterate. $\square$

<a id="lem-edge"></a>**Lemma `lem-edge` (the edge of the tube).** Let the known set be the half row $\{t=0,\
x_1\ge0\}$, or its image under a map with $|D\Psi-1|\le\Lambda$. Let $z$ be a point of the edge, and $F=dA$,
$d^*F=0$ in $B_h(z)$ outside the known set, $A$ tangentially zero on it. Then for every $\epsilon>0$ and small
$\Lambda$,
$\int_{B_r(z)}|F|^2\le C(r/h)^{3-\epsilon}\int_{B_h(z)}|F|^2$. So $\kappa\ge\frac32-\epsilon/2$. In the flat
case $\epsilon=0$ is allowed.

*Proof.* *Flat case.* Let $y,y'$ be the directions along the edge, and $h=1$, $\int|F|^2=1$. By Cartan's
formula $\partial_yA=i_yF+d(A_y)$. Here $A_y=0$ on the known set, so $\partial_yA$ is gauge equivalent to
$i_yF$, which is tangentially zero there. It solves the same equations. So by Caccioppoli's inequality all
derivatives of $F$ along the edge are bounded in $L^2$
on smaller balls, and by Sobolev's inequality in $y,y'$ also in $L^2$ of the plane $(x_1,t)$, uniformly in
$y,y'$. In this plane, outside the slit $\{t=0,x_1\ge0\}$:

* $F_{yy'}$ vanishes on the slit. By $dF=0$ its gradient in the plane consists of derivatives along the edge,
  so it is
  in $L^2$. Its Laplacian in the plane is $-(\partial_y^2+\partial_{y'}^2)F_{yy'}$, which is bounded in $L^2$.
* The vector $(F_{yx_1},F_{yt})$ has the curl $\partial_yF_{x_1t}$ and the divergence $-\partial_{y'}F_{yy'}$
  up to sign, and $F_{yx_1}=0$ on the slit. So up to a field that is bounded in $H^1$ it is the gradient of a
  function that vanishes on the slit.
* The gradient of $F_{x_1t}$ in the plane consists of derivatives of the other components along the edge.

A function with zero values on a slit and a Laplacian in $L^2$ is a multiple of $\varrho^{1/2}\sin(\varphi/2)$
plus a function in $H^2$ on each side. So $\int_{|(x_1,t)|<r}|F|^2\le Cr$, uniformly in $y,y'$. Here the
fields in $H^1$ of the plane give only $r^{2-\epsilon}$. Integrate over $|y|,|y'|\le r$. *Perturbation.*
Compare with the flat case in every ball, as for `lem-slope`. $\square$

*Use.* The near cells are chosen such that the known set stays of one of these forms at every scale: next to
the row it is $\{|t|\le\varphi\}$ with a small Lipschitz constant, and at the edge $\{|t|\le\varphi,\
x_1\ge\psi\}$, where $\varphi$ vanishes at the edge and $\psi$ is a function along the edge, both with small
Lipschitz constants.
To add one cell at a time, let $\varphi_j(x)=\min_n(v_n^{(j)}+\Lambda|x-x_n|)$ for a net of points $x_n$, and
change one value $v_n$ in each step. This changes $\varphi_j$ only within a distance $C\Lambda^{-1}$ times the
change, and $\varphi_j$ always has the Lipschitz constant $\Lambda$.

*The exponents suffice.* A sealing surface meets the row in two dimensions and the edge in one. So one needs
$\kappa>1$ next to the row and $\kappa>\frac12$ at the edge. Both hold. The sharp value at the edge is
$\frac32$.

<a id="lem-hole"></a>**Lemma `lem-hole` (radii just above the width of the tube).** Let the row be known
outside the tube. Divide the tube into cells of side $g$ along the sphere, and let $\bar\theta_c$ be the
average over the cell $c$ of the transport across the tube. Let $F=dA$ minimise the action in a ball $B_h$
about a point of the tube among
fields that vanish on the known row and have $\bar\theta_c=0$ for all $c$, with given values outside. Then for
$Cg\le r\le h$, $\int_{B_r}|F|^2\le C(r/h)^{2\beta}\int_{B_h}|F|^2$ with some $\beta>0$.

*Proof.* Let $s\ge Cg$, and let $\chi$ be one on $B_{s/2}$ and zero outside $B_s$. In the annulus
$S=B_s\setminus B_{s/2}$ choose the gauge such that $A$ vanishes on the known row. Since $\bar\theta_c=0$,
Poincaré's inequality holds near the tube on the scale $g$, and elsewhere on the scale of the distance from
the row. So
$\int_S|A|^2\le Cs^2\int_{S'}|F|^2$ with a slightly larger annulus $S'$. The variation $\chi^2A$ vanishes on
the known row, but its averages are not zero. They are at most $C(g/s)|\theta|$, and can be corrected by a
field near the tube whose energy is at most $C(g/s)^2\int_{S'}|F|^2$. Testing with the corrected variation
gives
$\int_{B_{s/2}}|F|^2\le C\int_{S'}|F|^2$. Add $C\int_{B_{s/2}}|F|^2$ to both sides and iterate. $\square$

*The earlier proposal for the tube.* Below the gap the intended local
models are the row, an edge, or the unconstrained field. At intermediate
radii it was proposed to add the averages $\bar\theta_c$ to the observations.
An estimate for an unscaled group element in `lem-rotation` does not give
arbitrary precision for the scaled transport averages, and the latter
change the conditional law. At larger radii adding the whole reached row
also requires paying for the added observations. The estimates for that
step are discussed in `lem-whole-collar` and `lem-beyond-mass`. This earlier
proposal is not used to deduce a uniform ring estimate.
*The initial data.* With no observed row the bulk comparison has no held row links.
For the rotation event $G_z$ let $T_{\rm loc}$ be the part of $\mathcal Y_k$ in the ball.
If the comparison has been transferred to the microscopic ball with excess at most $p'$,
and $T_{\rm loc}$ is computed in that ball, then
$$
 \mathbb P(\mathbb P(G_z\mid T_{\rm loc})>\lambda_0\mid e)
 \le 2\lambda_0^{-1}\mathbb P(G_z)+p'.
$$
Use the excess bound on the event in the outer probability and apply Markov's inequality
under the unconditional law. This step requires the local conditioning indicated in the formula.

<a id="lem-local"></a>**Localisation for a given field (`lem-local`, proposed finite-level bound).** Let $A$
be a region of side at
most $k^Ca_i$ and $A^+$ its neighbourhood of radius $\rho=b^Ca_i$, and $j_0=i+\lceil C'\log k\rceil$. Let
$V_i$ have plaquettes of at most $b^{C}X_i^{-1/2}$ in the neighbourhood of radius $k^{31}a_i$ of $A$. Given
$V_i$, the fields $V_j$, $i<j\le j_0$, in $A$ and
outside $A^+$ are independent up to $e^{-k^c}$ in variation.

*Argument to be checked.* *Regular finer fields.* We claim that, given $V_i$, all $V_j$ with $j\le j_0$ have
plaquettes of at
most $\epsilon_0=2b^{C}X_i^{-1/2}$ near $A^+$, up to a probability $e^{-k^c}$. Let this hold for $V_j$. Given
$V_j$, the potential of $V_{j+1}$ is convex on the product of balls of `p-convex`, with a second derivative of
at least $cX_j$
and decaying rows. At its minimum the plaquettes are at most $CL^{-2}$ times those of $V_j$ nearby, plus
$CX_j^{-1}$ from the corrections. For large $L$ this is at most $\frac12\epsilon_0$. A deviation by
$\frac12\epsilon_0$ at a given place has a probability of at most $\exp(-cX_j\epsilon_0^2)\le\exp(-cb^{2C})$,
by the logarithmic Sobolev inequality for convex
potentials. Fields outside the balls contain a failure or a large noise, with the price $e^{-cX_j}$ per place,
as in `p-bad`. There are at most $k^{C''}$ places and $C'\log k$ levels.

*One step.* On these fields `p-convex` gives $|\operatorname{Cov}|\le CX^{-1}e^{-cd}\|\nabla F_1\|\|\nabla
F_2\|$ for the law of $V_{j+1}$ given $V_j$, with $d$ the distance in units of $a_{j+1}$. By the computation
of $K(L,R)$ in the proof of `p-step` the fields $V_{j+1}$ in $A$ and outside the neighbourhood of radius
$\rho2^{-(j-i)-1}+\dots$ are independent up to
$k^Ce^{-c\rho_j/a_j}$, where the margins $\rho_j=\rho2^{-(j-i+1)}$ have the sum $\rho$. In mesh units
$\rho_j/a_j\ge b^C(L/2)^{j-i}$. This step still requires the uniform bound on the minimiser and
the conditional comparison after the preceding levels have been exposed.

*What `p-sample` gives.* Choose $C'$ so that the range of the sampler starting at $j_0$ is
less than $\rho/8$, leaving room in the preceding margins. Its joint variation error gives
$$
 \int \|\mathcal L(U\mid V_{j_0}=v)-\mathcal L(\widehat U\mid V_{j_0}=v)\|_1
       \,\mathcal L(V_{j_0})(dv)\le C e^{-c j_0^{3/2}} .
$$
The same integrated bound holds on adjoining $V_i$ by the Markov property of the history.
If the finite-level bound above holds, the local sampler applied on the two separated sets
then gives, with $\mu_v=\mathcal L((U_A,U_{\rm out})\mid V_i=v)$,
$$
 \int_{\rm regular}\|\mu_v-\mu_v^A\otimes\mu_v^{\rm out}\|_1\,\mathcal L(V_i)(dv)
 \le C(e^{-k^c}+e^{-c j_0^{3/2}}).
$$
Indeed the independent seed sets give a product kernel on the two finer neighbourhoods.
Replacing a joint law and each of its two marginals costs at most three times the joint
variation error. Here the exterior must be within the region covered by the coupled law.

This bound is integrated in $v$. Disintegration and Markov's inequality give a small **joint**
probability of a large change on observing $U_{\rm out}$. They do not give a bound at each
regular $v$, or after conditioning on a row, a prefix and an exterior field. Also $X_s$
records only part of $V_i$. Independence given the whole field does not imply independence
given that part. In particular neither comparison in `lem-seal` follows from this calculation.

*The start.* A leaf whose target and exterior are already reached variables and whose
observations are held links at that level can use the bulk comparison if its hypotheses hold.
For microscopic endpoints one still needs the comparison to the reached variables, including
the first record on the inner side of the second surface.

*On the lattice* the flat action of $V_i$ has a Hessian whose symbol is that of $|dA|^2$ up to a relative
error $O(a_i|p|)$, with exponentially decaying rows. In the comparison in a ball of radius $s$ in `lem-slope`,
`lem-edge` and `lem-hole` this adds $C(a_i/s)^c\int_{B_s}|F|^2$. These lemmas are used only for $s\ge b^Ca_i$,
where this is smaller than the other errors.

<a id="open-rings"></a>**What is missing (`open-rings`).**

1. **Observations on smaller intervals.** In `lem-middle-fill`, the
   comparisons with missing columns are needed only through the first
   $d$ intervals. These must include the masks generated by earlier
   groups. In particular the two-component issue of `lem-disconnected`
   cannot be ignored if both endpoints can form a joining transport.
   For the completely filled middle intervals see the proposed
   proof in `lem-filled-transfer`. For the other intervals the
   arguments in `lem-round-masks` and `lem-mask-centre` address
   the cost of the extra observations in (AC). They do not prove
   the bulk comparison in item 3 of (AC).
2. **Normalised Wilson action.** The patch estimates (WH), (WF) and
   (WC) use the indicated chart and reconstruction inputs. For an array
   (WTC) and (MIC) are conditional but integrate the angles. (PF9)
   is the proposed pointwise estimate at a sample of the true angular
   marginal for prescribed smooth macroscopic profiles in the rectangular
   geometry. In particular its proof accounts for the covariance in
   (VC) by (PF6). The proposed extension (AH) in measured logarithms
   treats every frequency on one square at a sample, with the Haar
   factors included. Check in particular the common product in (PV),
   the repeated vertices in (RH1), and the two summed slots in (AH3).
   The inverse in (AP) is computed after restriction to a square.
   A principal lower bound on each such square does not control the
   full matrix between the squares. The radius choice after (MF4)
   avoids this particular inference for larger rings. The bound is for the angular
   marginal with optional nonpivot coordinates frozen in the retained
   law. In particular (AP) loses a factor equal to the rank when
   used for arbitrary combinations of a list of prescribed directions.
   On a square of side $m$ sites with $m\gg\sqrt X$, even just
   the cosine modes of frequency at most $X^{-1/2}$ have rank of
   order $m^2/X$. The resulting bound times the cutoff cost
   $X/m^2$ is of order $i^\sigma$, which gives no small factor.
   This is a loss in that argument, not a lower bound on the true
   response. The mixed derivatives in the endpoint records and the extension
   on a common domain required by `lem-density` remain open.
3. **Propagation.** `lem-slit` gives a flat directional bound with the
   positive angular term supplied. `lem-density` needs the free covariance
   estimates with and without the surfaces fixed and a compatible count
   of modes. The count must use the same $M,C_1,C'$ as the raw cover.
   The conditioning at the remote boundary and the two ordered limits
   remain to be justified for the assembled construction.
4. **Loop class.** The reading argument in `q-loops` uses strict chord
   room for a finite list of shapes. Its conclusion applies to a net
   containing the required readings. One cannot extend it to a smaller
   prescribed class merely by enlarging $\Lambda_*$ in the proof.

The direct argument can start at $k^Cg$ if the preceding estimates hold
on the required larger rings. This makes no assertion of uniform decay
at all the intermediate radii.

*Earlier route, not used.*
For the earlier exterior-uniform argument the following steps remain before
`prop-rings` and `lem-count` apply.

1. Pass from the microscopic endpoints to the two reached records in `lem-seal` under the
   specified observations, including the first exceptional event at the second surface.
   Verify the conditional representation in (B) and the shell factorisations with the
   stencils used for the sheet.
2. Verify (F) for added cells and regular shells in the inherited conditional laws.
   In `lem-pair` this includes the prefix with the exterior fixed, and the dependence
   regions of the weights for separated concentric rings. Verify the uniform cell
   envelopes and the common-frame comparison in `lem-rotation`.
3. Check the starting estimates for the interval observations $C_i$ alone, the geometric
   counts in (K) through the moving front, and the single-path estimate with the local
   forward rules used in `lem-count`.

The regularity estimate below enters the second step.

<a id="est-near"></a>**Estimate `est-near` (open).** Let $N_z$ be the links of $V_i$ in a cell $Q_z$ of side
$h_0a_i$ next to the known row, where $i$ is an own level of a ring $\varrho$. If $T$ has no flag at $z$ and
the field $e$ outside $\varrho$ has no flags in the collar, then $N_z$ has a flag, given $(T,e)$, with
probability at most $p'$
plus the sum over pairs of disjoint children in `prop-rings`.

*Where it is used.* In hypothesis 1 of `lem-bulk`, in the bound of $M_l$ in `lem-pair`, and in (F) for the
shells and the added cells next to the row.

*Why `lem-cond` does not give it.* `lem-cond` holds the links $N$ and assumes that they are regular. But $T$
contains the finer field $V_l$ on the row. Given $T$, the law of $N$ has the additional factor $p(T\mid V_i)$,
which is not controlled for a given $T$. Without $e$ there is no difficulty: call $z$ a flag of $T$ if $N_z$
is irregular given $T$ with a probability above $\lambda_m$, as in
`lem-rotation`.

*What was tried.*
* *Rings about $z$ (correction).* The exceptional density on the **innermost** ring does
  not by itself cost a first power of its weight. Fix $T$, let $A$ be the flag at $z$ with
  $P(A)\le\lambda$, and let $X$ separate $A$ from the outer endpoint $e$. Write $J$ for
  the irregular values of $X$. Suppose the inner excess is at most $t_1$ for $x\notin J$,
  and the outer excess at $e$ at most $t_2$, both at tolerance $\delta$. Then
  $$
  Q(A)\le(1+\delta)P(A)+t_2\big((1+\delta)\lambda+t_1\big)+Q(A,X\in J).
  $$
  Indeed on $J^c$ integrate $P(A\mid x)$ against $Q_X$. The part dominated by
  $(1+\delta)P_X$ costs at most $(1+\delta)P(A)$ by the tower property, including **all**
  the inner exceptional density. The remaining positive measure has mass at most $t_2$,
  and $P(A\mid x)\le(1+\delta)\lambda+t_1$ there. More generally, for a chain of $n$
  rings, restrict to regular intermediate shells. At each step the dominated part again
  costs at most $(1+\delta)\lambda$, and the remaining measure multiplies the preceding
  supremum by $t_i$. For $t_i\le2$ this gives
  $$
    Q(A)\le C_n\lambda+\prod_i t_i+
       Q(A,\ \text{some intermediate shell irregular}).
  $$

  **Outermost regular shell.** In fact the last event can be reduced to simultaneous
  irregularity. Choose any nonempty set $D\subset\{1,\ldots,n-1\}$ of shells separated
  from the final ring. Write $J_i$ for irregularity of $X_i$. Then
  $$
    Q(A)\le (1+\delta)P(A)
       +t_n\left((1+\delta)\lambda+\max_{i\in D}t_i\right)
       +Q\left(A\cap\bigcap_{i\in D}J_i\right).
  $$
  To see this, condition on the incoming state $X_{n-1}$ of the last ring. Decompose
  its law under $Q$ into a measure dominated by $(1+\delta)P_{X_{n-1}}$ and a positive
  remainder of mass at most $t_n$. Propagate both measures inward by the same conditional
  kernels. The first contributes at most $(1+\delta)P(A)$ in total. For the second,
  inspect the shells from outside in and stop at the first regular $X_i$, $i\in D$.
  This choice uses only $X_i$ and the variables farther out. The inner conditional
  probability is therefore still $P(A\mid X_i)$, bounded by $(1+\delta)\lambda+t_i$
  by the comparison on ring $i$ and marginalisation to $A$. On paths which never stop,
  the propagated remainder is dominated by the full $Q$ law. This proves the bound.
  Each regularity decision must be available at its shell, with the collar included.

  In particular there is no sum over the possible stopping indices multiplying
  $\lambda$. The product term is covered by a sum of disjoint pairs if each selected
  ring qualifies as disjoint from the final one in the recursion. The simultaneous
  irregularity probability is under the exterior-conditioned law. Its unconditioned
  counterpart alone does not control it.
* *Comparing two outsides directly.* If all fields are regular up to $E$ times the normal size, a change of
  $e$ changes probabilities inside by at most $e^{CE^2}$. An irregular field inside has the price
  $e^{-cE'^2}$. This is enough only if $E'$ is a large multiple of $E$. So the thresholds would grow by a
  factor at each scale.

*Means over $e$.* Uniformity in $e$ is more than is needed. `lem-count` uses only means over $e$ with weights
from further outside. If the weight and the irregular links belong to the same copy of the field, [the
weighted reverse estimate](../Archive/04-Wilson-RG/YM4_Weighted_Reverse.md) bounds such means, see `q-paths`.
But in the part on one cell of the proof of `prop-rings` the field $\sigma$ in the shell is also drawn given
$T'$ only, independently of $e$.
Then the weight and the flag are in two copies that share $T'$.

<a id="lem-mirror"></a>**Lemma `lem-mirror` (two copies from one field).** Let $T_0$ be the whole microscopic
field at time zero, on the torus together with the row at the opposite time. Let $g\ge0$ and $h\ge0$ be
functions of the field in the upper half, and $\theta$ the reflection in time. Then
$$
  \mathbb E\big[\mathbb E[g\mid T_0]\,\mathbb E[h\mid T_0]\big]=\mathbb E[g\cdot h\circ\theta].
$$
So let $h$ be the indicator of irregular links at $z$ and let $g$ depend on the field outside a ball about $z$
that is symmetric under $\theta$. Then the left side is at most $2\,\mathbb E[g]\,\mathbb E[h]$ up to the
errors of `q-paths`.

*Proof.* Given $T_0$ the two halves are independent, and $\theta$ exchanges them and fixes $T_0$. So $\mathbb
E[g\cdot h\circ\theta\mid T_0]=\mathbb E[g\mid T_0]\,\mathbb E[h\mid T_0]$. The function $h\circ\theta$ is a
local event of the same field at the reflected place, and $g$ is a weight outside. $\square$

*What it does not cover.*

* *The tube.* The data $T$ do not contain the row in the tube. So the halves are not independent given $T$.
  The two copies have different fields in the tube.
* *More than two copies.* In the recursion each pair of children brings new fields drawn given $T'$. The lemma
  gives two copies. With Hölder's inequality for $M$ copies a product of $m$ rare events has only the bound
  $p^{m/M}$. This is enough if $M$ is bounded, but here $M$ grows like $m$.

*A possible way around the tube.* Compare $\mathbb E[F\mid Y]$ with its means over single tube cells $A_j$,
given all other links of the row. Then only one cell of the row is unknown. The rings about it contain no tube
and no edges, and the halves are independent given $T$ and the field near $A_j$. This needs an inequality
$$
  \mathbb E\operatorname{Var}(\phi\mid\mathcal Y_k)\le C\sum_j\mathbb E\operatorname{Var}(\phi\mid Y\setminus
  A_j),\qquad\phi=\mathbb E[F\mid Y],
$$
which is not proved. The usual proofs need an influence between the cells that is small uniformly in the other
data, and this is again a uniform bound.

<a id="lem-time"></a>**Lemma `lem-time` (the energy of $f$).** Let $F$ be real with $|F|\le1$, supported
at times at least $\epsilon$, and $f=\mathbb E[F\mid X_0]$. Let $X_\tau$ be the microscopic row at time
$\tau$, and $\mathcal Z$ any further data. Then
$$
  \mathbb E\operatorname{Var}(f\mid\mathcal Z,X_\tau)\le2\tau\langle f,Hf\rangle\le\frac{\tau}{e\,\epsilon}.
$$

*Proof.* The function $f(X_\tau)$ is known, given $X_\tau$. The conditional mean has the least square error.
So the left side is at most $\mathbb E|f(X_0)-f(X_\tau)|^2=2\langle f,(1-e^{-\tau H})f\rangle\le2\tau\langle
f,Hf\rangle$. Moreover $f=e^{-\epsilon H}\psi$ with $\|\psi\|\le1$, and $Ee^{-2\epsilon
E}\le(2e\epsilon)^{-1}$. $\square$

<a id="lem-moves"></a>**Lemma `lem-moves` ($f$ survives many moves).** Let $f$ be as in `lem-time`, and $W_r$
the set of points at distance less than $r$ from the sphere. Start with the true joint law of the field $U$
and the data $\mathcal Y_k$, which are kept fixed. Allow two kinds of moves:

* *near the sphere:* draw the field in a region $R\subset W_r$ anew, given the field outside $R$ and $\mathcal
  Y_k$. The region may depend on $\mathcal Y_k$.
* *away from the row:* draw everything anew, given $X_0$ and $\mathcal Y_k$.

Let $X_0'$ be the row after $n$ moves near the sphere and any number of the others. Then $\mathbb
E|f(X_0)-f(X_0')|^2\le 2n^2r/(e\epsilon)$. Suppose moreover that the law of $(X_0,X_0')$ differs in variation
by at most $\vartheta$ from the law of two rows that are independent given $\mathcal Y_k$. Then
$$
  \mathbb E\operatorname{Var}(f\mid\mathcal Y_k)\le\frac{n^2r}{e\,\epsilon}+2\vartheta .
$$

*Proof.* Every move keeps the true joint law. A move of the second kind does not change $f$. For one of the
first kind the old and the new row are independent and equally distributed, given the field outside $R$ and
$\mathcal Y_k$. So the mean square of the change is $2\,\mathbb E\operatorname{Var}(f\mid U_{R^c},\mathcal
Y_k)$. The row $X_r$ lies outside $R$. So this is at most $2r/(e\epsilon)$ by `lem-time`.
Add the $n$ changes in $L^2$. For the last claim use $\mathbb E\operatorname{Var}(f\mid\mathcal
Y_k)=\frac12\mathbb E|f(a)-f(a^*)|^2$ for two such independent rows, and $|f|\le1$. $\square$

<a id="est-mix"></a>**Estimate `est-mix` (open, another way to (H1'')).** There are $n_k$, $r_k$ with
$n_k^2r_k\to0$ and moves as in `lem-moves` for which $\vartheta_k\to0$.

By `lem-moves` $f$ is then a limit of functions of $\mathcal Y_k$, which is what `lem-germ` uses. For
$r_k=k^Cg_k$ one may take $n_k=g_k^{-1/2+\epsilon'}$ moves. Each of them may treat all cells of the tube at
once.

*Comparison with the other estimates.* This is a statement about the field only, without $f$. It is in
variation and on average over the data. In a coupling of two chains that start with independent rows given
$\mathcal Y_k$, each chain has the true law at every step. So an irregular field has its unconditional small
probability at each step. No law of the field is used for a given irregular or exceptional outside. It
replaces the inequality (P)
in [the sphere note](YM4_Sphere_Localisation.md#the-regular-case-of-p), which asks for all functions $f$ of
finite energy.

*Check in the free field.* The modes in one cell are forgotten after a bounded number of moves of size $g$.
The relative rotation $\theta$ of the two sides has the kinetic energy $\frac12g_r^2g\int|p_\theta|^2$, with
$g_r^2\sim1/k$, and by `est-mass` the stiffness $k(|\nabla\theta|^2+k^{-1}g^{-2}|\theta|^2)$. So its rate is
at least $c/(kg)$, and it is forgotten after $k^C$ moves. Without the mass
the rate would be $gq^2$ up to logarithms. For $q\sim1$ this needs $g^{-2}$ moves, and the estimate fails.
This agrees with the slow decay in the abelian theory.

*One ring is not enough.* Couple two chains block by block, with redrawings in balls of radius $bs$. A block
of side $s$ agrees after the move if the two outsides agree, or else with probability $1-\varepsilon$, with
$\varepsilon\sim b^{-\kappa}$. The sphere of radius $bs$ meets about $b$ blocks of the tube, but also about
$b^3$ blocks of the field off the row. These can disagree as well. So paths of
disagreements are rare only if $b^3\varepsilon<1$, and this is false for $\kappa<2$. This is the slow decay of
a massless field, and it does not depend on irregular places.

*What is enough.* Let the field off the row follow the row. Alternate the move that draws everything given
$X_0$ with a drawing of the whole $W_r$, where $r=g^{\delta}$. Suppose that a single tube cell and the field
outside $W_r$ influence each other, given the other data, by at most $(g/r)^\kappa$. After the first round
about $g^{-2}(g/r)^{\kappa}$ cells disagree. In the second round the fields outside $W_r$ agree up to a
probability $g^{-2}(g/r)^{2\kappa}$, and then the rows agree. For $\kappa>1$ and small $\delta$ this tends to
zero, and two rounds are enough. Irregular places that persist play no role.

*What this shows.* So `est-mix` needs the decay with $\kappa>1$ at all distances between $g$ and $r$, like
`est-R`. It may be used on average. But in the second round the two rows differ at a random set of cells that
depends on both chains. Comparing them one cell at a time leads to rows that do not have the true law. In
`lem-tube` the squares of the influences are added by a martingale,
and this difficulty does not occur. So `lem-moves` does not replace the decay in the rings. It can only help
to prove it. The common task of both ways is the decay with $\kappa>1$ on average, for two fields that share
$\mathcal Y_k$.

**The RG with the row held.** `est-near` is a question about the factor $p(T\mid V_i)$. Put $S_i=-\log p(V_i)$
and $J_i^T=-\log p(V_i\mid T)$. So $-\log p(T\mid V_i)=J_i^T-S_i$ up to a function of $T$. Keep $T$ fixed and
follow $J_i^T$ from the level $l$ to coarser levels.

<a id="lem-likely"></a>**Lemma `lem-likely` (the action with the row held).** Let $D$ be a set of $n$ links of
$V=V_i$, and $X=X_i$. Let $(v,T)$ have the true law.

1. For every $T$ and $V$, in logarithmic coordinates, $|\partial_eJ_i^T|\le CX$ and $\nabla^2J_i^T\le CX$.
2. For $t\ge1$, $|\partial_eJ_i^T(v)|\le Ct\sqrt X$ for all $e\in D$, off an event of probability
  $Cn\,e^{-ct^2}$.
3. For $s\ge C_1n\log X$, off an event of probability $e^{-s/2}$: $p(T\mid v')\le e^sp(T\mid v)$ for *all*
  $v'$ that agree with $v$ outside $D$.
4. Let $v''$ agree with $v$ outside $D$ and differ by at most $\delta X^{-1/2}$ on each link of $D$. Then on
  the event in 2, $J_i^T(v'')\le J_i^T(v)+Cn(t\delta+\delta^2)$.

*Proof.* The last step has the density $k(V\mid V_{i+1})$, a product over the links. Let $L=\nabla_V\log k$
and $Q=-\nabla_V^2\log k$, with $|L|\le CX$ and $|Q|\le CX$. Then
$$
  \nabla J_i^T=-\mathbb E[L\mid T,V],\qquad\nabla^2J_i^T=\mathbb E[Q\mid T,V]-\operatorname{Cov}(L\mid
  T,V)\le\mathbb E[Q\mid T,V].
$$
This is 1. For 2, $\mathbb E\exp(c|L_e|^2/X)\le C$ for the noise, and this passes to $\mathbb E[L_e\mid T,V]$
by Jensen's inequality. For 3, fix $v$ and $v'$. Then $\mathbb E[p(T\mid v')/p(T\mid v)\mid v]\le1$. Use
Markov's inequality and a net of $X^{Cn}$ points $v'$. Between them $\log p(T\mid v')$ varies by at most one,
since
$J_i^T$ and $S_i$ have derivatives at most $CX$. 4 is Taylor's formula. $\square$

*What this gives.* Let $T$ be such that 2 and 3 hold for some regular $v$. Let $e$ be a regular field outside
a ball $D$ of radius $(\log k)^C$ about $z$ that fits to $T$, and $V^0$ a regular field that continues $e$ to
$D$. After an interpolation between $e$ and $v$ in a shell, 3 bounds $p(T\mid V)$ from above for irregular
$V$, and 4 bounds it from below at $V^0$.
So a curvature of scaled size $E$ at $z$ has the price $e^{-cE^2}$ of the action, up to a factor $e^{(\log
k)^{C'}}$. This excludes $E\ge(\log k)^{C''}$, for *every* such $e$. It uses that $e$ outside the shell
influences the mean force $\mathbb E[L\mid T,V]$ in $D$ by less than $X^{-C}$. That is a decay on the scale
$a_i$ of finer fields given $V_i$. The finite-level bound in `lem-local` still requires
verification without $T$. With $T$ the required conditional estimate remains open.

*What it does not give.* The exponent $C''$ is larger than the one allowed for $e$. So the thresholds would
grow from scale to scale. To return to the original threshold one needs the Gaussian form of $J_i^T$ for
fields up to $(\log k)^{C''}$.

<a id="lem-price"></a>**Lemma `lem-price` (price of irregular links, without the row).** Write $U=V_{i+1}$, $V=V_i$
and $X=X_{i+1}$. Lengths are in units of $a_{i+1}$, and $L$ is the ratio of the step. Let
$$
  \Phi(U)=S_{i+1}(U)-\log k(V\mid U),\qquad \tau=\Lambda X^{-1/2},\qquad \Lambda=(\log X)^B .
$$
A plaquette of $U$ is *irregular* if its defect is at least $\tau$. A link of $V$ is irregular if its noise is
at least $C_2\tau$. The constants are chosen in the order $L$, $C_2$, $K$, $\zeta$, and then $i$ is large. Let
$A$ be a finite set of plaquettes of $U$ and links of $V$, and $D$ the set of links of $U$ within $KL$ of $A$.
Suppose that

* the plaquettes of $V$ within $2KL$ of $D$ have defect at most $\tau$,
* the irregular plaquettes and links within $2KL$ of $D$ are exactly those in $A$,
* within $20i^{24}$ of $D$ no defect and no noise is $\zeta$ or more, and every box of side $i^{100}$ has at
  most $Ci^3$ bad plaquettes of $U$.

Let $U^*$ minimise $\Phi$ over the links in $D$, in the chart of `p-convex`, with the other links held. Then
$$
  \Phi(U)\ge\Phi(U^*)+c_L\Lambda^2|A| .
$$
Given $V$ and the links outside $D$, the probability that the irregular set is $A$ and the third condition holds
is at most $\exp(-c_L\Lambda^2|A|)$, with a smaller $c_L>0$.

*Proof.* *The chart.* The kernel $k(V\mid U)$ and $S_{i+1}$ do not change under gauge transformations at the
sites that are not retained. Since all defects and noises are below $\zeta$, a choice of gauge at these sites
gives $U=e^v\widehat V$ with $|v|\le C_L\zeta\le\rho_0$ near $D$.

*Failures far away.* By the third condition `p-mandatory` applies, with $r=\lceil i^{24}\rceil$. The
coefficients $f_C$ of the components do not read the links in $D$. So a change of these links without new
failures changes the log of the coefficient by at most $|\Lambda_{\rm per}|e^{-cr}$, where $|\Lambda_{\rm
per}|\le e^{Ci}$ is the number of sites of the period. This is negligible. For the other terms `p-convex`
gives $c_LX\le\Phi''\le C_LX$ on the chart, with exponentially decaying rows, for the links in $D$ and the
others held.

*The minimiser is regular.* Let $W$ be the stationary field for $V$ alone. Its defects near $D$ are at most
$C_1L^{-2}\tau$, where $C_1$ does not depend on $L$, by [IV 2573] and [IV 3122]. Its noise is at most
$\frac14C_2\tau$ for a suitable $C_2$. The ordinary corrections have bounded first derivatives, so they move
the minimiser by at most $C_LX^{-1}$, which is less than $\tau$ times any fixed constant. Next to the boundary
of $D$ all defects and noises of $U$ are regular. So $|U-W|\le C_L\tau$ there, in the gauge above. The
difference of $U^*$ and $W$ solves a linear equation whose matrix is the mean of $\Phi''$ on the segment
between them. Its inverse decays exponentially, by the bounds for $\Phi''$. So
$$
  |U^*-W|\le C_L\tau\,e^{-c_L{\rm dist}(\cdot,D^c)} .
$$
Hence $U^*$ is in the interior of the chart and has no failures. On $A$ its defects are at most
$C_1L^{-2}\tau+C_L\tau e^{-c_LKL}\le\frac14\tau$, if first $L$ and then $K$ is large. In the same way its
noises on $A$ are at most $\frac12C_2\tau$.

*The gain.* Let $w=U-U^*$ in the chart. For every element of $A$ the defect or the noise of $U$ and $U^*$
differ by at least $c\tau$. So one of the links that it reads has $|w|\ge c_L\tau$. Each link is read by at most
$C_L$ elements. Hence $\|w\|^2\ge c_L\tau^2|A|$. The first derivative of $\Phi$ at $U^*$ vanishes, and so
$$
  \Phi(U)-\Phi(U^*)\ge\tfrac12c_LX\|w\|^2\ge c_L'\Lambda^2|A| .
$$

*The probability.* Use half of the last bound for the gain and half of $\frac12c_LX\|w\|^2$ for the integral.
The upper bound for $\Phi''$ gives the lower bound for the full integral. The quotient of the two Gaussian
integrals is at most $e^{C_Ln}$ for $n\le C(KL)^4|A|$ links. This is less than $\exp(\frac14c_L'\Lambda^2|A|)$
for large $\Lambda$. $\square$

*What it does not contain.* The row is not held here. With the row, $-\log p(T\mid U)$ has to be added to
$\Phi$. Failures at the fixed threshold $\zeta$ near $A$ are excluded as well.

<a id="est-held"></a>**Estimate `est-held` (open).** Let $T$ have no flags, and let $V_i$ be regular up to
$(\log k)^{C''}$ and fit to $T$. Then $\nabla^2J_i^T=X_i(\mathcal S_i+O(X_i^{-c}))$ with exponentially
decaying rows, where $\mathcal S_i$ is the free form with the row held.

With `lem-likely` and the decay just mentioned this implies `est-near`, by the Gaussian argument of
`lem-cond`, where the held row is now a boundary condition. On average over $(T,V_i)$, and for a ratio
$a_i/a_l\le k^{\epsilon_0}$, the estimate is (4) of [the pinned force
note](../Archive/08-Currents-and-forces/YM4_Pinned_RG_Force.md), see `q-pinned`.

*Induction over the levels.* One step is
$$
  e^{-J_i^T(V)}=\int e^{-J_{i+1}^T(U)}\,k(V\mid U)\,dU .
$$
It begins at the level $l$, where $T$ is a set of links of the field itself and $J_l^T=S_l$. Each step makes
an error of relative size $X^{-c}$. There are about $k$ steps, so the errors must not add up.

*The linear terms.* A term $\sum_c\ell_c(T)\cdot u_c$ next to the row would grow by $L^3L^{-2}=L$ in a step,
if the $\ell_c$ add up. It does not have to be followed. By 2 of `lem-likely` the gradient of $J_i^T$ at the
true field is at most $Ct\sqrt X$ at *every* level, by the noise of that level. If the second derivative is
known, the minimum of $J_i^T$ is then within $O(tX^{-1/2})$ of the true field near $z$.
So only the second and higher derivatives have to be followed.

<a id="lem-boundary"></a>**Lemma `lem-boundary` (errors next to the row shrink).** Consider flat data and free
forms. Let $\mathcal S_{i+1}$ be the form with the row held, and $\mathcal S_i(v,v)=\min_u\{\mathcal
S_{i+1}(u,u)+\sigma^{-1}\|v-Pu\|^2\}$, with the minimiser $u=Mv$. Let $\delta$ be a form on the links of the
level $i+1$ that is invariant under gradients of functions vanishing on the row, with
$$
  |\delta(u,u')|\le\varepsilon\sum_{e,e'}e^{-c(h_e+h_{e'}+|e-e'|)}|u_e||u'_{e'}| .
$$
Here $h_e$ is the height above the row in units of $a_{i+1}$. If $\mathcal S_{i+1}$ is changed by $\delta$,
then $\mathcal S_i$ changes to first order by a form $\delta'$ with the same bound on the level $i$, with
$C_0L^{-1}\varepsilon$ in place of $\varepsilon$. Here $C_0$ does not depend on $L$.
The curvature of $Mv$ is at most $C L^{-2}\sum_ce^{-c\,{\rm dist}(\cdot,c)/L}|v_c|$ up to the row, uniformly
in the number of levels. This is `lem-upto`.

*Proof.* The first variation of a minimum is the variation at the minimiser. So
$\delta'(v,v')=\delta(Mv,Mv')$. The field $Mv$ comes from a field on the level $l$ that vanishes on the row.
Choose the gauge without normal component, by a function that vanishes on the row. This does not change
$\delta$. Then $(Mv)_e$ is a sum of curvatures over the height, so
$|(Mv)_e|\le CL^{-2}(1+h_e)\sum_ce^{-c|e-c|/L}|v_c|$. Insert this in the bound for $\delta$. The sum over
$h_e$ converges, and there are $L^3$ links next to the row for each coarse cell. This gives $L^3\cdot
L^{-4}=L^{-1}$. $\square$

<a id="lem-upto"></a>**Lemma `lem-upto` (the free lattice field up to the row).** The bound for the curvature
used in `lem-boundary` holds in the following form. Let $u$ be the field on the level $l$ for which the
minimum is taken, zero on the row or on the layer $|t|\le ma_l$. In a ball of radius $s$ about a point of the
row, $a_l\le s\le a_i$, its energy is at most $C(s/a_i)^4\sup_c e^{-c'{\rm dist}(c)/a_i}|v_c|^2$. Here $C$
does not depend on $l-i$ or $L$.
So the links of the level $i+1$ within the height $h$ of the row satisfy $|(Mv)_e|\le CL^{-2}(1+h)\sup_c
e^{-c'{\rm dist}(c)/2a_i}|v_c|$ in a suitable gauge, as used there.

*Proof.* *The equation.* The minimiser satisfies $H_0u=P^*\lambda$ outside the row, where
$\lambda=\sigma^{-1}(v-P\cdots)$ is the residual at the level $i$ and $P^*$ the adjoint of all averagings from
$l$ to $i$. The trial field zero shows that the energy is at most $C\|v\|^2$. With weights $e^{c'{\rm
dist}/a_i}$ the same holds locally, since the form with $v=0$ is at least $ca_i^{-2}$ times the norm, in
physical units. So
$|\lambda|\le C\sup e^{-c'{\rm dist}/a_i}|v|$. The kernel of $P$ has the size $(a_l/a_i)^3$ per link,
uniformly in the number of steps, since the symbols of the steps are $1+O(p^2)$ at the momentum $p$ of their
mesh. So in units of $a_i$ the right side is a bounded current.

*Decay of the excess.* For a ball $B_s$ about a point of the row let $\Phi(s)$ be the mean over $B_s$ of
$|F-F_s|^2$. Here $F_s$ is the best constant field that is allowed at the row, that is, with $F_{ab}=0$ for
the spatial components. There are $\theta<1$, $K_0$ and $C$ with
$$
  \Phi(\theta s)\le\tfrac12\theta\,\Phi(s)+Cs^2\sup|f|^2+C(a_l/s)^{c}|F_s|^2\qquad(s\ge K_0a_l),
$$
where $f$ is the current. Otherwise take a sequence of counterexamples with $a_l/s\to0$ and $\Phi(s)=1$. In a
gauge with bounded first derivatives they converge, strongly in $L^2$, to a solution of the free equations in
a half ball that vanishes tangentially at $t=0$. By Caccioppoli's inequality on the lattice the energies
converge in smaller balls. After an odd reflection the limit is smooth,
so its excess decays like $\theta^2$. This is a contradiction for small $\theta$. The last term in the
inequality is the error of the field with constant curvature on the lattice. It solves the equations up to a
current within $Ca_l$ of the row.

*Sum.* So $\Phi(s)^{1/2}$ is summable over the scales, and the constants $F_s$ stay bounded by $C\sup
e^{-c'{\rm dist}/a_i}|v|$, for $s\ge K_0a_l$. Below $K_0a_l$ there are boundedly many steps. This is the bound
for the energy. For the links of the level $i+1$ use the energy in a ball of radius $C(1+h)a_{i+1}$, the gauge
without normal component, and that they are averages of $u$ plus residuals of the same size. $\square$

At an edge of the tube `lem-edge` gives $|(Mv)_e|\le CL^{-3/2+\epsilon}$ in the same way, and there are $L^2$
cells along the edge. This gives $L^2L^{-3+2\epsilon}=L^{-1+2\epsilon}$. In terms of operators,
$\operatorname{tr}F_{ab}^2$ and $\operatorname{tr}F_{0a}^2$
have the dimension four on a boundary of dimension three. The Chern–Simons term has dimension three, but it
is odd under reflections. This agrees with the Schrödinger functional, which needs no boundary
counterterm in the pure gauge theory.

*The plan for `est-held`.* Let $\varepsilon_i$ be the relative error of $\nabla^2J_i^T$ next to the row for
regular fields. Away from the row $J^T-S$ is exponentially small, and $S$ is known. Given $(T,V_i)$, the field
$V_{i+1}$ has the potential $J_{i+1}^T-\log k(V_i\mid\cdot)$. On regular fields it is convex by the hypothesis
for $i+1$. Its minimum has curvature $L^{-2}(\log k)^{C''}$, which is regular. So the conditional law is
nearly Gaussian and local, and
`lem-likely` excludes the other fields. The formula for $\nabla^2J_i^T$ in `lem-likely` then gives
$$
  \varepsilon_i\le C_0L^{-1}\varepsilon_{i+1}+C\varepsilon_{i+1}^2+X^{-c},\qquad\varepsilon_l=0 .
$$
So $\varepsilon_i\le2X^{-c}$ at all levels, if $L>4C_0$. This also gives the decay on the scale $a_i$ that is
needed after `lem-likely`.

*What is missing in this plan.*

1. *The step for the interacting field.* One has to prove the recursion for $\varepsilon_i$. The estimates are
  those of `p-convex` and `lem-cond` with $J_{i+1}^T$ in place of the action. The background field enters
  through covariant differences. In `lem-upto` only the
  scales between $a_{i+1}$ and $a_i$ are used, so their effect does not add up over the levels.
2. *Flags of $T$ at much finer levels.* In a cell of side $a_i$ there are $L^{3(j-i)}$ cells of a finer level
  $j$ next to the row, and some of them have flags if $j-i$ is large. Such a place has an effect of at most
  $L^{-4(j-i)}$ at the level $i$, by the count in `lem-boundary`. So rare flags should not matter. But next to
  them $J_j^T$ is not convex, and the step has to be done with these places held.
3. The data of `prop-rings` contain microscopic cells next to the row, and the row has the tube as a gap. The
  induction has to allow this.

*Other steps to be checked independently:*

1. the two conditional replacements in `lem-seal` for reached records,
2. the conditional law in `lem-cond`, including the density corrections over $k^{30}$ meshes,
3. the disjointness and prefix assumptions in `lem-pair`,
4. the bound on the minimiser in `lem-local`,
5. the single-path input to `lem-count` and the tapered front in `lem-front`.

### The form of the action in a ring

Take the surfaces $\{|x|+|t|=r_i\}$ about a point of the sphere, with rounded tips. Let $C_i$ be the known
links of $V_l$ between two of them. They fill a layer of $2m$ levels, whose width is less than every scale of
the ring.

<a id="est-form"></a>**Estimate `est-form` (open).** Off an event of probability $k^{-q}$, given $C_i$ and the
data $\mathcal N$
of `lem-extra`, the field near the ring has a density $e^{-S}$ in the small-field coordinates on the mesh of
`lem-holes`, with $S''=\mathcal Q+R$. Here $\mathcal Q$ is the free form with the known links held and with
the mass of
`est-mass` at the tube, and $R$ is as in `lem-density` with a small $\vartheta$. See [`open-form`](#open-form).

<a id="lem-ring"></a>**Conditional conclusion (`lem-ring`).** If the two
endpoint records with the interval data held satisfy `lem-density`,
including its free block and dimension estimates with the actual cutoff
counts, then `est-R` holds for every $\kappa<s$. Indeed take
$p=C_q\log k$, so $p\eta=o(b^{-\kappa})$ and the two exceptional probabilities
are at most $k^{-q}$. If the estimates are first proved on a modified
joint law, errors negligible in integrated variation pass to the original
conditional product by disintegration and to the two tails by clipping
with one additional factor $O(b^\kappa)$. The identifications needed for
`est-form` and the count near the opening are separate issues. See the
end of `lem-slit`. Adding extra observed data in the earlier route also
requires the comparison in `lem-extra`.

### Irregular cells under the law of the field

Here $V_j$ is the reached field of `q-recovery`, and $f_p(V)$ the defect of a plaquette. All indices $j$
satisfy $K-j\ge C_0\log j$ for the cutoff $K$.

<a id="lem-mixed"></a>**Lemma `lem-mixed`.** Take nested tilings of the period by cells of sides
$b_1>\dots>b_n$, with an even number of cells of each tiling in every direction of the next larger one and of
the period. Let $F_\lambda\ge0$ be bounded functions of the links strictly inside
disjoint cells $\lambda$ of these tilings. Then $\mathbb E\prod F_\lambda\le\prod\mathcal
N_\lambda(F_\lambda)$, with the norm of `p-chess` for the size of $\lambda$.

*Proof.* Apply `p-chess` to the largest tiling. The entry of a cell is $F_\lambda$, or the product $G$ of the
functions of the smaller cells inside it. The norm $\mathcal N(G)$ is a root of the mean of the reflected
copies of $G$. The reflections of the larger tiling preserve the smaller ones. So this
mean is of the same kind, with smaller cells only. Every $F_\lambda$ occurs in it once for each large cell,
which cancels the root. Repeat for the next size. $\square$

<a id="lem-single"></a>**Lemma `lem-single`.** For a given plaquette $p$ at mesh $a_j$ and $B>\frac92$,
$\mathbb P\big(f_p(V_j)>(\log j)^BX_j^{-1/2}\big)\le C\exp(-c(\log j)^{2B})$.

*Proof.* Take a cell of side $ba_j$ with $b\asymp C(\log j)^2$ and $p$ in its centre. The sum in part 2 of
`p-forward` is dominated by its first term, $Cj\,b^4e^{-cb}\le1$. So the conditional probability of the event
given the microscopic field is at most $C$ times the probability $d$ from a computation in the
cell. By `p-chess` and `p-pressure`, $\mathbb Ed\le e^{C(1+\log j)}(\mathbb E_Dd)^{1/16}$ for the cube $D$ of
side $2ba_j$. By `p-forward` on $D$, $\mathbb E_Dd$ is at most $C$ times the probability of the event on $D$.
Argue there as for `p-bad`. A failed test costs $e^{-cX_j}$. If all tests pass, the action is at least
$cX_jf_p^2\ge c(\log j)^{2B}$. The mass is at least $\exp(-Cb^4(1+\log X_j))\ge\exp(-C(\log j)^9)$. Since
$2B>9$ and $X_j\ge cj^{1/4}$, the claim follows. $\square$

<a id="lem-weight"></a>**Corollary `lem-weight`.** Let $a_x\ge0$ be numbers for the cells $x$ of all meshes
with indices $j(x)\ge ck$, with $\sum_xa_x\le k^C$. Let $B_x$ be the event that a plaquette within $(\log
j(x))^C$ mesh units of $x$ fails the bound of `lem-single`. Then for every $q$ and large $k$,
$\sum_xa_x1_{B_x}\le k^{-q}$ off an event of probability $k^{-q}$.

*Proof.* A cell has at most $(\log j(x))^{C'}$ such plaquettes. So the mean of the sum is at most
$k^C\exp(-c'(\log k)^{2B})$. Use Markov's inequality. $\square$

So irregular cells next to the known links do no harm, although there are arbitrarily many of them on fine
scales, as long as they enter with weights of bounded sum. The energy of a far field in the cells is such a
weight.

In the main route only indices $j\le l(k)$ occur, and the cutoff $K$ is removed first. So the meshes close to
the cutoff play no role.

<a id="lem-nested"></a>**Lemma `lem-nested` (the count in `q-paths`).** Let $o$ be a point. Let $B_j$ be the
event that some plaquette of $V_i$, or some last noise, with $|i-j|\le A\log j$ and at distance at most
$j^Aa_j$ from $o$, exceeds $(\log j)^{B}X_j^{-1/2}$. For suitable constants there are functions $0\le D_j\le1$
of the
microscopic links at distance between $j^{-C_1}a_j$ and $j^{C_1}a_j$ from $o$ with
$$
  \mathbb P(B_j\mid U)\le D_j+e^{-c(\log j)^5},\qquad\mathbb E\prod_{j\in J}D_j\le\prod_{j\in J}e^{-c(\log
  j)^5},
$$
if successive indices $j<j'$ of $J$ satisfy $j'-j\ge C_2\log j'$.

*Proof.* *Moving a failure away from $o$.* At a step the defects of the output are bounded by $(1+CsH)M$
applied to those of the input, plus $C$ times the last noises at the plaquette. Here $M\ge0$ has finite range
and column sums at most $\frac1{16}$, by the contraction in
[IV 1936](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1936). The kernel $H$ comes from the drift. It decays exponentially, by the first derivative bound and the transport of the noise in IV. The time $s$ is chosen small, so the column sums are at most $\frac14$. Let $D=C_*(\log j)^6$, and $F_i$ the sum of the defects at mesh $a_i$ within $Da_i$ of $o$. If all
plaquettes at mesh $a_{i+1}$ at distance between $Da_{i+1}$ and $CDa_{i+1}$, and the noises near $o$, are
below $t=(\log j)^{20}X_j^{-1/2}$, then
$F_i\le\frac14F_{i+1}+CD^4(t+e^{-cD})$. Iterate $C\log j$ times towards finer meshes, and use $F\le CD^4$ at
the end. This gives $F_i\le(\log j)^BX_j^{-1/2}$ for $B=60$. So a failure near $o$ has a *witness*: a large
noise, or a plaquette above $t$ at distance at least $Da_i$ from $o$ at a mesh $a_i$ with $|i-j|\le C\log j$.
There are at
most $j^C$ possible witnesses.

*Probability.* The noises have the conditional probability $e^{-c(\log j)^{40}}$ given everything else. For a
plaquette witness take a cell of side $(\log j)^6a_i$ about it, which does not contain $o$. Replace its
conditional probability by that of the computation in the cell, as in `lem-single`. Let $D_j$ be the sum of
these over the witnesses, at most one. For indices
separated as assumed, the cells of the witnesses are disjoint. For given witnesses choose a common offset of
nested tilings such that a fixed fraction of the cells lie inside cells of the tilings with a margin. It
exists by averaging over the offset. Drop the others, and apply `lem-mixed` and the proof of `lem-single` with
cells of side $(\log j)^6a_i$. The mass costs
$C(\log j)^{25}$, and the witness gains $c(\log j)^{40}$. Sum over the witnesses. $\square$


### Check in the free gauge field

<a id="lem-bump"></a>**Lemma `lem-bump` (free gauge field).** Let $\varphi$ be a function on the row with
$0\le\varphi\le u$ and Lipschitz constant $\Lambda$. Let
$K=\{t\le\varphi(x)\}$, and $Q_r=\{|x|<r,\ t<r\}$. For $\epsilon>0$ there is $C=C(\epsilon,\Lambda)$ with the
following properties.

1. Let $F=dA$ satisfy $d^*F=0$ in $Q_h\setminus K$, with $A$ tangentially zero on the boundary of $K$. Then
  for $u\le r\le h$
$$
  \int_{Q_r}|F|^2\le C(r/h)^{4-\epsilon}\int_{Q_h}|F|^2 .
$$
2. Take the Gaussian field with the action $\frac12\int|dA|^2$, given its values in $K$. Let $c$ be the region
  between $\varphi$ and a larger
   function with the same bounds that differs from $\varphi$ only for $|x|\le u$. Then the maximal correlation
  of the field in $c$
   with the field outside $Q_h$ is at most $C(u/h)^{2-\epsilon}$.

*Proof of 1.* Set $F=0$ and $A=0$ in $K$.

*The strip.* The map $t\mapsto t-\varphi(x)$ flattens $K$ and gives an equation with bounded measurable
coefficients in a half space. After a reflection the inequalities
of Caccioppoli and Sobolev–Poincaré hold on all cubes, with $A$ in a suitable gauge. By Gehring's lemma $F$
is in $L^p$ for some $p>2$, with the usual bound. By Hölder there is
$\beta>0$ such that the integral of $|F|^2$ over $Q_{r/2}\cap\{t<2u\}$ is at most $C(u/r)^\beta\int_{Q_r}|F|^2$.

*Comparison.* Choose the gauge near $K$ in which $A$ has no time component. The gauge function vanishes on
$K$. Then $|A(x,t)|\le\int_0^t|F(x,\tau)|d\tau$. Let
$\eta(t)$ be $0$ for $t<u$ and $1$ for $t>2u$, and $\tilde A=\eta A$. Let $\delta^2=\int_{Q_{r/2}}|F-d\tilde
A|^2$. By the bound of the strip
$\delta^2\le C(u/r)^\beta\int_{Q_r}|F|^2$. Let $A^0$ minimise the action in $Q_{r/2}\cap\{t>u\}$ with
$A^0=\tilde A$ on the outer boundary and $A^0=0$ for $t=u$, and let $F^0=dA^0$. The form
$A^0+A-\tilde A$ has the boundary values of $A$ and vanishes on $K$. Since $F$ is minimal,
$\|F\|\le\|F^0\|+\delta$ on $Q_{r/2}$. So $\|d\tilde A\|\le\|F^0\|+2\delta$, and by
orthogonality $\|d\tilde A-F^0\|^2=\|d\tilde A\|^2-\|F^0\|^2\le4\delta\|F^0\|+4\delta^2$. Hence
$\int_{Q_{r/2}}|F-F^0|^2\le C(u/r)^{\beta/2}\int_{Q_r}|F|^2$.

*Iteration.* Reflect $F^0$ at $t=u$, with the components along the row odd and those with a time index even.
It stays closed and coclosed, so its components are harmonic, and its energy in $Q_{\theta r}$ is at
most $C\theta^4$ times that in $Q_{r/2}$. So
$$
  \int_{Q_{\theta r}}|F|^2\le\big(C\theta^4+C(u/r)^{\beta/2}\big)\int_{Q_r}|F|^2 .
$$
Fix $\theta$ with $C\theta^4\le\frac12\theta^{4-\epsilon}$ and iterate from $h$ down to $r=Mu$ with a large
$M$. $\square$

*Proof of 2.* Let $y$ be a linear function of the field outside $Q_h$ with variance one. It is represented by
a field $F_y=dA_y$ of energy one, with $A_y=0$ on $K$ and $d^*F_y=0$ in $Q_h\setminus K$. The part
of the variance explained by the field in $c$ is the squared distance of $F_y$ from the fields $dA$ for which
$A$ is a pure gauge on $K\cup c$, with a gauge function that is zero
on $K$. Let $A'$ be $A_y$ in the gauge above and $\chi$ a cutoff that is one on $c$ and zero outside $Q_{Cu}$.
Then $A_y-\chi A'$ is allowed. So the squared distance is at most
$\int|d(\chi A')|^2\le C\int_{Q_{Cu}}|F_y|^2\le C(u/h)^{4-\epsilon}$. For Gaussian fields the maximal
correlation is attained at linear functions. $\square$

*Use.* The region inside a surface $\{|x|+t=r\}$ is a set $K$ as in the lemma, with $u=r$. At larger scales it
looks flat, so
it does not change the exponent. The lemma has the whole row held. The tube is treated in `lem-slit`.

### Decay for a small perturbation of the free action

*Setting.* Let $E$ be a finite-dimensional space of fields $a$ and $d:E\to L^2$ a linear injective map, the
curvature. Let $\mathcal Q(a,b)=(da,db)$, and let $T$ be the orthogonal projection of $L^2$ onto the range of
$d$. Let $\mu$ be the probability on $E$ with density $e^{-S}$, where
$S''(z)=\mathcal Q+R(z)$. For a weight $W>0$ on the underlying space write $\|F\|_W^2=\int W|F|^2$. Suppose
that $T$ has norm at most $C_W$ on $L^2(W)$, that $C_W\ge1$, and that for all $z$
$$
  |R(z)(a,b)|\le\vartheta\,\|da\|_{W^{-1}}\|db\|_W,\qquad|R(z)(a,b)|\le\vartheta\,\|da\|\,\|db\|,\qquad
  C_W\vartheta\le\tfrac12 .
$$

<a id="lem-cov"></a>**Lemma `lem-cov`.** Let $F_1,F_2$ be smooth with $|\partial_aF_i|\le m_i\|1_{A_i}da\|$
for all $a$, with functions $m_i(z)$. Then
$$
  |\operatorname{Cov}(F_1,F_2)|\le2C_W\sup_{A_1}W^{-1/2}\sup_{A_2}W^{1/2}\,(\mathbb Em_1^2)^{1/2}(\mathbb
  Em_2^2)^{1/2} .
$$

*Proof.* Let $L$ be the generator with $\mathbb E[FLf]=\mathbb E\langle\nabla F,\mathcal Q^{-1}\nabla
f\rangle$. Solve $Lf=F_2-\mathbb EF_2$ and put $\omega=\mathcal Q^{-1}\nabla f$, a function with values in
$E$. Differentiating the equation gives $L\omega+\mathcal Q^{-1}S''\omega=\mathcal Q^{-1}\nabla F_2$, that is
$$
  (L+1)\,\omega=\mathcal Q^{-1}(\nabla F_2-R\,\omega),\qquad\operatorname{Cov}(F_1,F_2)=\mathbb
  E\,\partial_\omega F_1 .
$$
Here $L$ acts on the components separately. So $(L+1)^{-1}=\int_0^\infty e^{-t}e^{-tL}dt$ is an average of
Markov operators, and it is a contraction on functions with values in a Hilbert space, for every norm of that
space. By the hypothesis $\nabla F_2=d^*\phi$ with $\phi$ supported in $A_2$ and $\|\phi\|\le m_2$. In the
same way
$R\omega=d^*\phi'$ with $\|\phi'\|_W\le\vartheta\|d\omega\|_W$. As $d\mathcal Q^{-1}d^*=T$, the norm
$N=(\mathbb E\|d\omega\|_W^2)^{1/2}$ satisfies $N\le C_W\sup_{A_2}W^{1/2}(\mathbb Em_2^2)^{1/2}+C_W\vartheta
N$. So $N$ is at most twice the first term. Finally
$|\partial_\omega F_1|\le m_1\sup_{A_1}W^{-1/2}\|d\omega\|_W$. $\square$

The choice of $\mathcal Q^{-1}$ in $L$ is the point. The operator $L+1$ does not move anything in space. Only
$T$ does, and this is the free field.

*Cells.* Divide the half space above the row into cells $Q$ of side $u_Q$ at a height comparable with $u_Q$.
For two cells let $D=\max(u_Q,u_{Q'},|x_Q-x_{Q'}|)$ and $\kappa_\sigma(Q,Q')=(u_Qu_{Q'}/D^2)^\sigma$.

<a id="lem-diag"></a>**Lemma `lem-diag`.** For $\frac32<\sigma'<\sigma$,
$\sum_{Q''}\kappa_\sigma(Q,Q'')\kappa_{\sigma'}(Q'',Q')\le C\kappa_{\sigma'}(Q,Q')$, and the same with the
factors exchanged. If $T$ is the projection for the free field with the row held, then
$\|1_QT1_{Q'}\|\le C\kappa_\sigma(Q,Q')$ for every $\sigma<2$.

*Proof.* *Composition.* Let $u,u'$ be the sides of $Q,Q'$, $D$ their distance as above, and $v$ the side of
$Q''$. There are $(e/v)^3$ cells $Q''$ at distance about $e\ge v$ from a given point. Since $2\sigma'>3$, the
sum over $e$ is dominated by the smallest $e$. Consider $Q''$ closer to $Q$ than to $Q'$, with $v\le D$.

* If $v\le u$, the sum is at most
  $(u/v)^3(v/u)^\sigma(vu'/D^2)^{\sigma'}\le\kappa_{\sigma'}(Q,Q')(v/u)^{\sigma+\sigma'-3}$.
* If $u<v\le D$, it is at most $(u/v)^\sigma(vu'/D^2)^{\sigma'}=\kappa_{\sigma'}(Q,Q')(u/v)^{\sigma-\sigma'}$.

If $Q''$ is closer to $Q'$ and $v\le u'$, the sum is at most $(uv/D^2)^\sigma(v/u')^{\sigma'}(u'/v)^3$, which
is at most $\kappa_\sigma(Q,Q')(v/u')^{\sigma+\sigma'-3}$. For $u'<v\le D$ it is
$(uv/D^2)^\sigma(u'/v)^{\sigma'}\le(u/D)^\sigma(u'/D)^{\sigma'}(v/D)^{\sigma-\sigma'}$. For $v>D$ it is
$(u/v)^\sigma(u'/v)^{\sigma'}$. All these
are summable over dyadic $v$.

*The projection.* In the flat half space one may use reflection directly.
Extend incoming two-forms with tangential components odd and normal components
even. The full-space exact-form projection $d\Delta^{-1}d^*$ preserves this
parity and restricts to the projection with relative boundary condition.
Indeed the potential $d^*\Delta^{-1}$ has zero tangential trace by parity
and the orthogonality identity follows by reflection of the variations.
Away from the diagonal its kernel is bounded by $C|x-y|^{-4}$ by the
second derivative of the fundamental solution. When the enlarged cells
are separated at distance comparable with $D$, the block norm is at most
$Cu^2(u')^2D^{-4}$. If $D$ is comparable with the larger height while
the heights are widely different, the vertical distance itself gives this
separation, including for the reflected cell. In the remaining case the
heights are comparable and the norm bound one suffices. $\square$

This proves the flat projection assertion. Additional pins change the
boundary problem, as specified in `lem-density`.

<a id="lem-gauge"></a>**Lemma `lem-gauge`.** There is an operator $H$ from $p$-forms to $(p-1)$-forms on the
half space with $dH+Hd=1$ on forms that vanish tangentially on the row. Its kernel is at most $C|z-z'|^{-3}$
and vanishes unless $|z-z'|\le Ct$, for $z=(x,t)$. Every one-form that vanishes on the row
differs from exactly one form $a$ with $Ha=0$ by some $d\lambda$ with $\lambda=0$ on the row, and $a=H\,da$.
For $f_Q(a)$, the norm of the pair $(da,t^{-1}a)$ on $Q$, the operator from sources of this kind to these
pairs is bounded by $C\kappa_\sigma$ for every $\sigma<2$.

*Proof.* For $y$ in the unit ball let $\gamma_s(x,t)=(x+sty,(1-s)t)$. This contracts the half space to the
row. The homotopy formula gives $d H_y+H_yd=1-\gamma_1^*$, and $\gamma_1^*$ vanishes on the forms considered.
Average over $y$ with a smooth density. In the average $z'=\gamma_s(z)$ has density at most $C(st)^{-3}$ with
respect to
$dx'\,dt'/t$, and the speed is at most $Ct$. As $|z-z'|\asymp st$, this gives the bound of the kernel. Put
$\lambda=Ha$. Since $H=0$ on functions, $H(a-d\lambda)=0$, and $Ha=0$ gives $a=H\,da$. If $H\,d\lambda=0$ and
$\lambda=0$ on the row, then $\lambda=0$.

The norm of $t^{-1}H$ from a cell of side $u'\le Cu$ to $Q$ is at most $Cu^{-4}u^2u'^2=C(u'/u)^2$, and it
vanishes for other cells that are not near. For cells near $Q$ the kernel is integrable. So $t^{-1}H$ is
bounded by $\kappa_2$ in this sense, and `lem-diag` applies to the products with $T$. $\square$

So the gauge $Ha=0$ replaces the inequality of Hardy. It is local on the scale of the height, which the gauge
without time components is not.

<a id="lem-density"></a>**Lemma `lem-density` (mixed derivative and density).** Let $x,y$
be linear restrictions to the two surfaces of radii $r,br$ in the fixed finite-dimensional
coordinates of `lem-cov`. Give each trace its minimum-extension energy norm. Write
$F a=(F_D a)_D$ for the linear array with $f_D(a)=\|F_D a\|$, including the curvature
and the gauge-controlled potential. Use the following free estimates explicitly:

* $F^*P F=\mathcal Q$ with $P$ a bounded block diagonal operator selecting the
  energy components, and $\|F a\|\le C\|a\|_{\mathcal Q}$.
* $F\mathcal Q^{-1}F^*$ and $F_0\mathcal Q_0^{-1}F_0^*$ have block norms bounded
  by $C\kappa_\sigma$. The subscript zero denotes restriction of the domain
  and form to the common kernel of both traces. Use the cell counting and
  convolution estimates of `lem-diag`.
* There are bounded linear lifts $J_x,J_y$ realising the two trace increments
  separately, zero on the opposite surface. Their arrays are supported in the
  inner and outer neighbourhoods, respectively, separated by $cbr$, with at
  most $C(r/u)^3$ and $C(br/u)^3$ cells of side $u$, respectively, and at most
  $(\log k)^C$ coordinates in each cell. The respective largest sides are
  $Cr$ and $Cbr$.

The second estimate is required also with both surfaces fixed. It is not a
consequence of a matrix inequality between the two covariances. In a graded
application these properties must be checked for that free form and those
coordinates. Suppose on the entire coordinate space $S''=\mathcal Q+R$ with
$$
 |R(z)(a,b)|\le\vartheta\sum_{D,D'}\kappa_\sigma(D,D') f_D(a) f_{D'}(b),
 \qquad 3/2<s<\sigma<2 .
$$
For sufficiently small $\vartheta$ let $w$ be the density of $(x,y)$ relative to
the product of its marginals. With $\eta=(\log k)^C b^{-s}$ sufficiently small,
$|\log w|\le Cp\eta$ outside mass $Ce^{-cp}$ under each law, for $p\ge1$.
Consequently $|w-1|\le Cp\eta$ in the range $p\eta\le1$ needed here.

*Proof.* The scalar matrix $\kappa_\sigma$ is bounded on the counting second
norm. Indeed use Schur weights $u^{3/2}$ at side $u$. Summing the distance shells
at side $v$ first leaves at most $C(\min(u,v)/\max(u,v))^{\sigma-3/2}$
in the weighted row sum. In particular $S''\ge\mathcal Q/2$.
Put $D_*= \mathcal Q^{-1}F^*P$ and $B(z)=D_*^* R(z)D_*$. Then $D_*F=1$,
$$
                 S''=F^*(P+B)F .
$$
For input supported on one array cell, $F D_*$ has the indicated free decay.
Apply the assumption on $R$ to two such inputs. Two convolutions in `lem-diag`
give $\|B_{DD'}\|\le C\vartheta\kappa_\tau(D,D')$ for $s<\tau<\sigma$.
For equal exponents first decrease the middle exponent to $\tau$. This establishes
a block representation even if the possible arrays $F a$ are constrained.

Set $a=J_x\dot x$ and $a'=J_y\dot y$. Differentiating the integral on the affine
fibre with the fixed linear lifts gives exactly
$$
 M[\dot x,\dot y]=\partial_{\dot x}\partial_{\dot y}\log w
 =\operatorname{Cov}_{x,y}(\partial_a S,\partial_{a'} S)
       -\mathbb E_{x,y} S''[a,a'] .
$$
The marginal logarithms have no mixed derivative. The last term is needed even
for disjoint supports when the Hessian has tails. Write $C=P+B$ in this proof
and let $L$ be the conditional generator with metric $\mathcal Q_0^{-1}$ as in
`lem-cov`. On arrays depending on the remaining variables put
$$
 K=(L+1)^{-1}F_0\mathcal Q_0^{-1}F_0^* .
$$
Its blocks have operator norms on conditional $L^2$ bounded by $C_0\kappa_\sigma$,
since the scalar resolvent is a contraction and acts componentwise. The differentiated
Poisson equation for $\partial_{a'}S$ in `lem-cov` gives
$F_0\omega=K(C F a'-B F_0\omega)$. Therefore, with constant arrays embedded in
conditional $L^2$ on the right and expectation taken on the left,
$$
 M=(FJ_x)^*\,\mathbb E_{x,y}
      \left[C\sum_{n\ge0}(-KB)^n K C-C\right](FJ_y).
$$
The middle operator has block norms bounded by $C_1\kappa_s$.
Indeed $KB$ is bounded blockwise by $C_2\vartheta\kappa_\tau$, and multiplying
a $\kappa_s$ bound by this costs $C_3\vartheta$ by `lem-diag`. This proves
convergence uniformly on the fibres, including the two end multiplications.

Restrict the middle matrix to the indicated two neighbourhoods before composing
with the bounded lifts. A block has squared Hilbert-Schmidt norm bounded by its
smaller dimension times its squared operator norm. Hence
$$
 \|M\|_{\rm HS}^2\le C\sum_{u\le Cr,\,v\le Cbr}(\log k)^C
   (r/u)^3(br/v)^3(uv/(br)^2)^{2s}\le(\log k)^C b^{-2s}.
$$
Here one sums squares of blocks of an operator, not squares of a scalar majorant
after summing over cells. Both dyadic sums converge since $2s>3$.

*From the derivative to the density.* The conditional mean of
$\Psi=\nabla_x\log w$ given $x$ is zero. The conditional Poincaré inequality
and the Hilbert-Schmidt bound on its $y$ derivative give
$\mathbb E[|\Psi|^2\mid x]\le C\eta^2$. Conditional concentration for $|\Psi|$
then gives $\|\Psi\|_p\le C\sqrt p\,\eta$. The same holds with the roles reversed.
These inequalities follow from the logarithmic Sobolev inequality for the
strongly convex law and its affine restrictions, pushed to the trace spaces.
The trace maps have norm at most one in the specified quotient norms.
The joint logarithmic Sobolev moment inequality now gives
$\|\log w-\mathbb E\log w\|_p\le Cp\eta$. The mean under the joint law is
the relative entropy and is between zero and $C\eta^2$ by the product
logarithmic Sobolev inequality applied to $\sqrt w$. Thus the stated tail holds
under the joint law. Summing the exponential tail of $|\log w|$ gives
$\mathbb E_{\rm joint}w^{-2}\le C$ for sufficiently small $\eta$, and
Cauchy-Schwarz transfers the tail to the product. $\square$

### Irregular cells as a small potential, or as data

<a id="lem-gas"></a>**Lemma `lem-gas`.** Let $\Gamma$ range over the connected sets of cells, where cells are
joined if they are neighbours. Let $h_\Gamma$ be a function of the field in the cells next to $\Gamma$, with
$|h_\Gamma|\le\epsilon^{|\Gamma|}$, and
$$
  |\partial_ah_\Gamma|\le\epsilon^{|\Gamma|}\sum_{Q\sim\Gamma}f_Q(a),\qquad|\partial_a\partial_bh_\Gamma|\le\epsilon^{|\Gamma|}\sum_{Q,Q'\sim\Gamma}f_Q(a)f_{Q'}(b),
$$
where $Q\sim\Gamma$ means that $Q$ is in or next to $\Gamma$. Let $Z=\sum\prod h_\Gamma$, the sum over the
finite families of sets $\Gamma$ no two of which are neighbours. If $\epsilon$ is small, then $-\log Z$ has a
second derivative of the form required in `lem-density`, with $\vartheta\le C\epsilon^{1/2}$. This does not
depend on the number of cells.

*Proof.* A cell has a bounded number of neighbours, so there are at most $C^n$ connected sets of $n$ cells
that contain a given cell. For small $\epsilon$ the cluster expansion converges. It gives $\log
Z=\sum_X\phi_X$ over connected $X$, where $\phi_X$ is a sum of products of functions $h_\Gamma$ whose sets
cover $X$. Differentiate the products. Each derivative
falls on one factor and gives one more factor $\sum_{Q\sim\Gamma}f_Q$. So
$|\partial_a\partial_b\phi_X|\le(C\epsilon^{3/4})^{|X|}\sum_{Q,Q'\sim X}f_Q(a)f_{Q'}(b)$. Sum over the $X$
next to given $Q$ and $Q'$. They have at least $c\,n(Q,Q')$ cells, where $n$ is the distance in steps between
neighbours. As
$\kappa_\sigma(Q,Q')\ge e^{-Cn(Q,Q')}$, the sum is at most $C\epsilon^{1/2}\kappa_\sigma(Q,Q')$ for small
$\epsilon$. $\square$

*Use.* Suppose that the known links next to a set $\Gamma$ of cells are regular. Let $h_\Gamma$ be the ratio
of the integral over the irregular fields in $\Gamma$ to that over the regular ones, for the same regular
field next to $\Gamma$. An irregular field costs at least $\ell^{2p}$ in the action, and the volume costs a
smaller power of $\ell$. So $|h_\Gamma|\le e^{-\ell^{c}|\Gamma|}$. Each derivative costs a power of $\ell$,
since $|\partial_aS|\le\ell^Cf_Q(a)$ for a regular field. So `lem-gas` applies. The irregular cells are then
part of $R$. In particular they need not be held, and it does not matter that there are infinitely many
of them near the row. This is the exponentiation in Core. It has to be carried out for the mesh of `lem-holes`.

<a id="lem-extra"></a>**Lemma `lem-extra`.** Let $\mathcal N$ be any further data. Then
$$
  \|\mathbb E[F\mid Y]\|^2-\|\mathbb E[F\mid\mathcal Y_k]\|^2\le\big(\|\mathbb E[F\mid Y,\mathcal
  N]\|^2-\|\mathbb E[F\mid\mathcal Y_k,\mathcal N]\|^2\big)
     +\big(\|\mathbb E[F\mid\mathcal Y_k,\mathcal N]\|^2-\|\mathbb E[F\mid\mathcal Y_k]\|^2\big).
$$

*Proof.* $\|\mathbb E[F\mid Y]\|\le\|\mathbb E[F\mid Y,\mathcal N]\|$. $\square$

*Use.* Next to a cell where the known links are irregular, the field is irregular as well, and
$h_\Gamma$ is not small. Let $\mathcal N$ be the field in these cells and next to them, for cells of index
between
$\alpha k$ and $l$ outside the tube. It depends on $\mathcal Y_k$ which cells these are. The first bracket is
the sum of
`lem-tube` with $\mathcal N$ added to the data. The second is the total squared influence of the cells of
$\mathcal N$ on $F$. A cell of side $u$ has the squared influence $u^{4-\epsilon}$ by the rings about it.
There are at most $Cu^{-3}$ of them. So the second bracket is at most $C\sum_{u\le a_k^\alpha}u^{1-\epsilon}$,
which tends to zero, even without using that these cells are rare.

With $\mathcal N$ the known set $K$ is the row with bumps of all sizes. A bump of size $v$ at distance $e$
from a cell matters only if $v$ is comparable with $e$. Such bumps are rare on every scale. `lem-bump` allows
bumps that are small compared with the distance, and at the other scales a constant factor is lost.
That the losses do not add up has to be shown with `lem-weight`.

### Core's step with held links

<a id="lem-holes"></a>**Lemma `lem-holes` (Core's step with prescribed regions).** Let $E$ be a set of
microscopic links. Let $N_{n+1}$ be
the union of the cubes of Core's grid $\mathsf r_{n+1}$ that meet $E$. In
[Core's definition of the regions of a step](../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L12929 "def:step-regions") replace
$Z'_n$ by $Z'_n\cup N_{n+1}$ in (i) and (ii). Then
[the identity of the step](../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L13203 "thm:step-identity") holds for these regions. Each
$\Omega_{n+1}$ keeps a distance of eight cubes of $\mathsf r_{n+1}$ from $E$. The links of $E$ are never
integrated. So the identity holds
conditionally on them.

*Proof.* With the change, $D_1$ and $D_2$ are smaller, and $D_3$ and $\Omega_{n+1}$ are formed from them as
before. The proof of the identity
inserts a partition of unity over the cubes of $D_1$, a gauge fixing at the points of $D_2$, and a partition
of unity over the cubes of
$D_3$. Each of these is an identity for every choice of the set. The proof then uses the following facts.

* $D_2\subset\mathbb T\setminus Z'^{\sim5}_n$, so the gauge fixing takes place in $\Lambda_n$ and does not
  change the averages. This still holds.
* $\Omega_{n+1}\subset D_2\subset D_1$, and every cube of $\Omega_{n+1}^{\sim2}$ lies in $D_3$ and in neither
  $\mathsf P$ nor $\mathsf Q$. This follows
  from the formula for $\Omega_{n+1}$, which has not changed.
* Where the integrand does not vanish, the tests hold on $\Omega_{n+1}^{\sim2}$. This is the hypothesis of the
  lemma on the old tests.

Nowhere does it use that a cube outside $D_1$ comes from a failed test. The change of variables concerns the
links with an end in $\Omega_{n+1}$
only. The links of $E$ belong to $V_0^{\rm out}$ in the first step and to the fixed fields of the label in the
later ones. The factor $\Phi$ in the
identity is arbitrary, apart from an invariance in blocks away from $E$. So it may contain any function of the
links of $E$. $\square$

*Size of the boundary terms.* This is a count of powers, not a proof. The boundary terms of Core are $O(1)$ and
analytic with radius $g_j\ell_j^{q_0}$, where $\ell_j=\log g_j^{-2}$. A link lies in the supports of at most
$C\ell_j^{4r}$ of them that are not small, and each reads at most $C\ell_j^{4r}$ links. So their second
derivative
is at most $Cg_j^{-2}\ell_j^{8r-2q_0}$. The gap of the action next to the known links is at least
$cg_j^{-2}\ell_j^{-2r}$. So $q_0>5r$ is enough. Core has $q_0>p_0$ and $2p_0>18r+1$.

<a id="open-form"></a>**What is missing for `est-form` (`open-form`).** Take for $E$ the known links of $V_l$ in
`lem-holes`, started from the density of $V_l$ instead of the Wilson action. Around $E$ the fields then live
on a mesh that becomes coarser away from $E$. The data are held
links, so no likelihood of fine data given a coarse field occurs. In
[Core's form of a density](../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L12850 "def:density") the exponent is minus the action of the minimal configuration, with the weight $g_j^{-2}$ in the layer $j$, plus regular and boundary terms.

1. *Irregular cells are rare.* For the reached fields of `q-recovery` this is `lem-weight`. The mesh of
  `lem-holes` uses Core's averages $M^j(U)$. These are local functions of $U$, so the proof of `lem-single`
  should apply, with
   [Core's sum over the irregular regions](../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L17440 "prop:summed-factors") on a small torus.
2. *Their effect.* If the known links are regular, irregular cells are part of $R$ by `lem-gas`. The bound of
  $h_\Gamma$ has to be proved for the mesh. Next to irregular known links the field is added to the data by
  `lem-extra`. Then the bumps in $K$ have to be counted.
3. *The bound of $R$.* In the gauge $Ha=0$ the second derivative of the action at a field $z$ with curvature
  $F$ contains, besides the free form, the terms $(da,[z,b])$, $([z,a],[z,b])$ and $(F,[a,b])$. For a regular
  field $|z|\le\ell^CX^{-1/2}t^{-1}$ and $|F|\le\ell^CX^{-1/2}t^{-2}$. So these
   terms are of the form required in `lem-density`, with $\vartheta=\ell^CX^{-1/2}$. The determinant of the
  gauge is that of $1+H\operatorname{ad}z$. Its second derivative is bounded in the same way by
  $\ell^CX^{-1}$. What remains is to carry this over to the mesh variables, for which the action is the
  minimal one.
4. *The strength.* In the ring $X_j$ lies between $X_{\alpha k}$ and $X_l$, which are comparable. But it
  varies over the ring, so it has to be
   a weight in $\mathcal Q$, and `lem-bump` is needed with it. The weight changes by a factor $1+O(\log k/k)$
   over a power of $k$ in the distance. (With the microscopic row as data it would grow without bound.)
5. *Other terms.* The boundary terms are small by the count after `lem-holes`, if $q_0$ is large. The action
  is defined for small fields only and has to be extended without losing the bounds. `lem-bump` is needed on
  the lattice.
6. *The tube.* The decay is `lem-slit`. The terms of $R$ near the tube contain $\theta$ and have to be bounded
   in cells of side $e_0$. The random mass is treated in `lem-mass`. For `est-mass` one needs the quadratic
  form of the least action of the known links in a
   region of side $k^Cg$, in frames with any relative rotation $h$. The nonlinear terms of the cells of side
  $u$ at distance $D$ have the size
   $\ell^CX^{-1/2}(u/D)^2$, and there are $(D/u)^3$ of them. So they cannot be summed in absolute value. Their
  signs are random, and the squares have a bounded sum. So the cells below the side
   $k^{-c}g$ have to be integrated first, by the steps of `lem-holes`, and only the averages on this scale
  enter the least action.
7. *Inside and outside.* The logarithmic Sobolev inequality is needed for the law of the two surfaces, which
  includes the fields beyond them.

### The tube and the rotation of the two sides

The known links form two parts, inside and outside the ball, separated by the tube of width $g$. Each is known
up to its own gauge. After a choice of these gauges, let $\theta(s)$ be the parallel transport across the tube
at the point $s$ of the sphere, in logarithmic coordinates and averaged over a cell of side $g$.

*Why it matters.* In the free field a potential that vanishes on both parts can still have $\theta\ne0$. A
constant $\theta$ costs no energy. If $\theta$ varies, the energy is about
$X\log(\rho/g)\int|\nabla\theta|^2ds$ for variations at length $\rho$. So $\theta$ is a massless field on a
surface of two dimensions. Its average over a circle of radius $\rho$ makes a random walk in
$\log\rho$. Such averages at the radii $r$ and $br$ are strongly correlated, and `est-R` would be false. This
is the situation in an abelian theory. In the non-abelian theory the known links determine the averages of
$\theta$, as follows.

<a id="est-mass"></a>**Estimate `est-mass`.** Let the action be minimised over the other links near the
tube, for given known links and given $\theta$. In regular blocks its second derivative in $\theta$ is
$$
  X\log(\cdot)\,|\nabla\theta|^2\text{ part}+g^{-2}\int(m_0+V)\,|\theta|^2ds ,
$$
up to terms $\ell^Cg^{-1}|\theta||\nabla\theta|$ and $\ell^CX^{1/2}|\nabla\theta|^2$. Here $c\le m_0\le C$ is
a number, and $V$ is a local
function of the known links with
$|V|\le\ell^C$. For some $c_1,c_2>0$ and every $q$, the average of $V$ over a given block of side $k^{c_1}g$
is at most $k^{-c_2}$, off an event of
probability $k^{-q}$. Values of $\theta$ in such a block away from the centre of the group are excluded in the
same sense.

*Status.* The patch marginal is treated in `lem-patch-integral` and
`lem-fine-angular`. The argument through (PF9) treats smooth
large-scale directions on a flat array with both observed portions.
The assertion for the full joint graded density, with the local
coefficient and uniform spatial bounds above, remains open.
In the variable form $V$ may be a symmetric endomorphism, with
$V|\theta|^2$ denoting $\langle\theta,V\theta\rangle$ and the block
bound in operator norm.

*Setting.* Let $x$ be the potential of the known links inside, in their own gauge. Let $y$ be that of the
known links outside together
with the non-constant part of $\theta$, in the gauge outside. For one colour component of the free field,
$(x,y)$ is Gaussian. Let $P$ be the inverse of its covariance
$G$. The least action for given known links and $\theta$ is $\frac12\langle(x,y),P(x,y)\rangle$. If the two
sides have the constant relative rotation $h$, it is
$$
  S(h)=\tfrac12\langle(x,\operatorname{Ad}_hy),P(x,\operatorname{Ad}_hy)\rangle .
$$
Let $\rho_j\in[0,1)$ be the canonical correlations of $x$ and $y$, and $N=\sum_j\rho_j^2/(1-\rho_j^2)$.

<a id="lem-mean"></a>**Lemma `lem-mean` (the mass in the free field).** Let the field be generated with $h=1$.

1. For every $h$, $\mathbb
  E[S(h)-S(1)]=N\operatorname{tr}(1-\operatorname{Ad}_h)=\frac12N\|1-\operatorname{Ad}_h\|^2$, with the
  Hilbert–Schmidt norm.
2. Let $\rho_j\le1-1/\Lambda$ for all $j$, and $p\ge1$. Off an event of probability $Ce^{-cp}$, for all $h$ at
  once,
$$
  S(h)-S(1)\ge\tfrac12N\|1-\operatorname{Ad}_h\|^2-C\big((\Lambda Np)^{1/2}+\Lambda
  p\big)\|1-\operatorname{Ad}_h\| .
$$
3. For the planar geometry, averaged transports and linear gauges specified below,
   $cA/g^2\le N\le CA/g^2$ at sufficiently large $g$ in mesh units.

*Proof.* *1.* The blocks $P_{xx}$ and $P_{yy}$ commute with constant rotations. So $S(h)-S(1)=\langle
x,P_{xy}(\operatorname{Ad}_h-1)y\rangle$. Its mean is
$\operatorname{tr}(\operatorname{Ad}_h-1)\operatorname{Tr}(P_{xy}G_{yx})$. From $PG=1$,
$P_{xy}G_{yx}=1-P_{xx}G_{xx}$. By the formula for the inverse of a block matrix
$P_{xx}=(G_{xx}-G_{xy}G_{yy}^{-1}G_{yx})^{-1}$, so $P_{xx}G_{xx}$ has the eigenvalues $(1-\rho_j^2)^{-1}$, and
$\operatorname{Tr}(P_{xy}G_{yx})=-N$. For an orthogonal matrix $O$,
$\operatorname{tr}(1-O)=\frac12\|1-O\|^2$.

*2.* In canonical coordinates the pairs $(x_j,y_j)$ are independent, and $P_{xy}$ has the entries
$-\rho_j/(1-\rho_j^2)$. So $S(h)-S(1)=\langle M,\operatorname{Ad}_h-1\rangle$ with the
matrix $M=-\sum_j\frac{\rho_j}{1-\rho_j^2}x_j\otimes y_j$ in the colours, and $\mathbb EM=-N$. The entries of
$M+N$ are quadratic forms in independent Gaussians. The sum
of the squares of their coefficients is at most $C\Lambda N$, and the largest coefficient is at most
$C\Lambda$. By the inequality of Hanson and Wright
$|M+N|\le C((\Lambda Np)^{1/2}+\Lambda p)$ off an event of probability $Ce^{-cp}$. The event does not depend
on $h$.

*3. Lower bound for the planar geometry below.* In one colour
$N\ge\sum_j\rho_j^2=\|G_{xx}^{-1/2}G_{xy}G_{yy}^{-1/2}\|_{\rm HS}^2$.
Use $cA/g^2$ pairs of tangential curvature readings at separation $O(g)$
across the opening, centred at tangential positions at least $C'g$ apart.
One can take smooth nonnegative bumps of radius $\epsilon g$ on the row
at $x=\pm 2g$ for the component in the two directions along the opening.
After rescaling to unit $g$ the limiting cross kernel at the two centres is
$-(\partial_1^2+\partial_2^2)c|z|^{-2}>0$ along the normal axis.
The flat symbol and first two difference bounds give convergence off the
diagonal by dyadic Fourier summation. The scaled variances are bounded above
by the kernel bound after shifting the tangential derivatives to the bumps
(the row singularity $|z|^{-2}$ is integrable in three dimensions).
Thus for fixed small $\epsilon$ the normalised covariance exceeds a positive
constant for sufficiently large mesh ratio. The two individual covariance
matrices have off-diagonal row sums $O((C')^{-4})$ by fourth-power decay
on the two-dimensional array. Whitening loses at most a constant factor
in the squared Hilbert-Schmidt norm. Restricting either canonical subspace
to these readings cannot increase the sum of squared correlations.

*Upper bound by extension.* Here is a proof for a planar square of side $R$,
$A=R^2$, with the two observed portions of the row in a fixed enlargement of the square
and of normal depth comparable with $R$. Use the full-space flat covariance in
the cover, on the straight lattice. Write $s$ for the two tangential coordinates
and $(x,t)$ for the spatial normal and time, with the two portions at $t=0$,
$x\le-g$ and $x\ge g$. Round the endpoints to links, and take averages over
tangential squares of side comparable to $g$. Work in mesh units, $g\gg1$.
The constants below are independent of $R/g$ and $g$.

For the gauge-fixed potential write $\mathcal H$ for the energy space. We use
$\|h\|_{\mathcal H}\asymp\|\nabla h\|_2$ and the bounds
$|\nabla^a G_0(z)|\le C(1+|z|)^{-2-a}$ for $0\le a\le2$ on its ambient inverse
kernel. These are the flat symbol bounds used in `lem-reached-joint`. We distinguish
this kernel from the covariance $G$ of the observations. Use the following linear
choice of frame on each observed portion. In the quotient norm of restriction
from $\mathcal H$, project the tangential links orthogonally onto gradients
$d\lambda_\pm$ there and subtract them. The scalar functions $\lambda_\pm$
are unique modulo constants. Under addition of a gradient this procedure adds
the corresponding scalar to $\lambda_\pm$ modulo constants. In particular the
transport variable is the cell average of
$$
       \int_{-g}^{g}h_x\,dx+\lambda_-(-g,s)-\lambda_+(g,s)
$$
modulo a common constant, with the integral denoting the sum on links. These
observations annihilate gradients and so may be computed in the ambient gauge.
Use a basis without redundant coordinates.

Let $h_j$ be an orthonormal basis of the Riesz representatives of the span of
the inner observations. For each $j$, impose the same inner data as $h_j$
and zero outer data, including the nonconstant transports. The minimum of
$\|h-h_j\|_{\mathcal H}^2$ summed over $j$ is exactly $N$. Indeed whiten the
inner data, for which the $h_j$ are the minimum-energy lifts of the unit vectors.
The squared norms with the outer data also fixed are the diagonal entries of
the inverse conditional covariance. Subtract the identity using orthogonality
and take the trace. Consequently **any** collection of admissible corrections
gives an upper bound.

First multiply $h_j$ by a scalar cutoff $\chi$ which leaves the inner portion
unchanged and vanishes on the outer portion. Choose $\chi=1$ outside a fixed
larger box. In the box take a smooth transition across $x=0$ of width
comparable with $g+|t|$, constant already for $|x|\ge(g+|t|)/2$, using
a final transition at scale $R$ to the exterior value one. Wherever $\chi-1$
or its first differences are nonzero, distance to the inner support is at least
$c d$, with $d=g+|x|+|t|$ truncated at $R$, and $|\nabla\chi|\le C/d$.
On that region
$$
       \sum_j|\nabla^a h_j(z)|^2\le C d^{-2-2a},\qquad a=0,1 .
$$
In fact the representing column for the evaluation is a difference of order
$a$ of $G_0$ about $z$. Remove the part within $cd/2$ by a cutoff with first
difference $O(1/d)$. The column still pairs identically with every $h_j$,
because its inner readings are unchanged. The kernel bounds give squared
energy $O(d^{-2-2a})$ for the cut column. Apply Bessel's inequality.
The volume at dyadic $d$ is at most $C A d^2$. Thus
$$
        \sum_j\|(\chi-1)h_j\|_{\mathcal H}^2
              \le C\sum_{g\le d\le R} A/d^2\le C A/g^2 .
$$

*The nonconstant transport coordinates.* There are two contributions after
this cutoff. The direct path average on a cell is a functional of norm at most
$C$ on $\mathcal H$. For example use the trace bound on a three-dimensional
box $B$ of side $d$ in the row,
$$
  \|h\|_{2,B}^2\le C\big(d^{-1}\|h\|_{2,B^+}^2+d\|\nabla h\|_{2,B^+}^2\big)
      \le C d\|h\|_{\mathcal H}^2 ,
$$
where $B^+$ has depth comparable with $d$ and the last step uses four-dimensional
Sobolev. At $d=g$ apply Cauchy-Schwarz to the normal path sums divided by the
cell area, with $\chi$ included. By Bessel the sum of their squares over $j$
is bounded per cell. Each can be cancelled at energy cost at most a constant
times its square: take a smooth normal component of size $O(1/g)$ supported
strictly between the observed portions, of time depth $O(g)$, with tangential
support in the cell, normalised to average one. Use bounded overlap.

For the remaining term let $m_c$ be the average of $\lambda_-(-g,s)$ on a
tangential cell $c$. Neighbouring averages on squares of side $d$ and the
differences between parent and child averages define functionals of norm at
most $C$, uniformly at every scale. Indeed subtract a common mean in a box
on the inner side. Trace in the spatial normal direction and Poincaré give
$$
          |m_c-m_{c'}|^2\le C d^{-1}\|d\lambda_-\|_{2,B}^2
                              \le C\|h\|_{\mathcal H}^2.
$$
For the last inequality extend $d\lambda_-$ with minimum energy and use the
preceding trace bound and the contractive choice of frame. This proves the
bound also at a side of the square by using one-sided boxes.

To realise these differences as transports, let $f_d(s)$ be the partition
of unity interpolation of the side-$d$ averages, with bounded overlap and
first differences $O(1/d)$ for the partition functions. Use dyadic sizes down
to $g$ with the top interpolation constant. Extend the grid at the edges by
reflection. Outside the square taper to the top constant at distance $R$,
using a lateral cutoff on that scale. In a layer where
$d\asymp g+|x|+|t|$, interpolate between the two adjacent $f_d$, with first
differences of the interpolation weights $O(1/d)$. Denote the resulting scalar
with the top constant subtracted by $f$. Keep the finest interpolation fixed
for $|x|+|t|\le 3g$ and freeze to zero above scale $C R$. Let $\psi$ go from
zero to one between the two portions with transition width comparable with
$g+|t|$, as for $1-\chi$. Use the one-form $-f\,d\psi$, with the value of $f$
at the initial vertex. Its held links vanish. Its curl is a product of first
differences. In a box of side $d$ these are bounded by $C/d$ for $\psi$ and
by $C/d$ times a sum of boundedly many neighbouring and parent differences
for $f$ before the lateral cutoff. The energy due to these terms is at most
$C$ times the sum of squared differences over the boxes. The derivative of
the lateral cutoff costs in addition $C(d/R)^2$ times the squared difference
from the top mean per box. This latter functional has norm $O(1+\log(R/d))$
by telescoping. Bessel therefore bounds the sum of the curl energies over
$j$ by
$$
 C\sum_{d\ \mathrm{dyadic}}\frac{A}{d^2}
       \left[1+(d/R)^2(1+\log(R/d))^2\right]\le C A/g^2 .
$$
Here one uses the physical curl energy for this last correction: project
the constructed one-form off gradients in the ambient gauge before adding
it. This preserves every observation and costs at most a constant times
the curl norm squared by ellipticity on transverse forms. On the row the
mean transport of the correction equals minus the cell average of $f_g$
up to the discarded constant. Its discrepancy from $-m_c$ is a sum of local
mean differences with bounded coefficients. Correct these with the same
unit bumps as before. This constructs all the competitors and proves the
upper bound for the stated geometry. $\square$

*Largest canonical correlation on the same patch.* The above construction also
bounds $(1-\rho_{\max}^2)^{-1}$ by $C(1+\log(R/g))^3$. Here one needs the
operator norm, so apply it to a single unit linear combination of the $h_j$.
For an extension $h$ of unit energy and $g\le d\le R$,
$$
 \sum_{|s|\le C R,\ |x|+|t|\le Cd}|h|^2
        \le C d^2(1+\log(R/d)) .
$$
Indeed at fixed $s$ subtract the mean over a transverse square of side $d$
and use Poincaré. Compare this mean to the mean at size $R$ by successive
dyadic **annular** means, starting with the annulus of size $d$. Each difference
is controlled by the transverse gradient norm on the two adjacent annuli by
two-dimensional scaling. Cauchy-Schwarz costs the number of annuli and they
have bounded overlap. The final mean is bounded after summing over $s$ by
$C R^{-2}\|h\|_{2,B_{CR}}^2\le C$. The same estimate holds for a minimum
extension of the projected gradient by contractivity.

This bounds the cutoff cost at each dyadic $d$ by $C(1+\log(R/d))$.
For the sum of squared neighbouring or parent differences at $d$ use the
one-sided trace inequality above and bounded overlap in $s$, followed by
the transverse bound on the gradient extension. This gives the same estimate.
For the direct path terms use it at $g$. The lateral cutoff costs
$C(1+\log(R/d))^2$ per scale by the individual telescoping bound and the
factor $(d/R)^2$. Summing gives the asserted cubic logarithm by the
minimum-energy characterisation. This suffices for part 2 on polynomial
patches. No claim of a single logarithm in operator norm is required.

*Angular Hessian on the reference patch.* With the sign convention of part 2
the mean matrix is $-N\,{\rm Id}$. Thus the constant-angle second derivative
at identity is $\langle M,\operatorname{ad}_\xi^2\rangle$, of mean
$N\|\operatorname{ad}_\xi\|_{\rm HS}^2$. It is a symmetric quadratic form
in $\xi$, not generally scalar for a given realisation. The same entrywise
concentration gives
$$
 \left|\langle M,\operatorname{ad}_\xi^2\rangle
        -N\|\operatorname{ad}_\xi\|_{\rm HS}^2\right|
 \le C\big(\sqrt{\Lambda Np}+\Lambda p\big)
                      \|\operatorname{ad}_\xi\|_{\rm HS}^2
$$
simultaneously in $\xi$. On a square of side $k^{c_1}g$ take $p=(\log k)^2$.
The relative error is $O(k^{-c_1}(\log k)^C)$. The leading form is positive
definite for a compact simple Lie algebra by injectivity of $\operatorname{ad}$.
For a semisimple direct sum the comparison is componentwise.

On a polynomial chart of `lem-reached-joint` the same concentration transfers
to the **quadratic statistic** of the based cycle logs, provided the linear
observations of the statistic are those on that graph. Indeed they are
gradient-invariant linear forms, hence linear combinations of the fundamental
cycles, and the negligible exceptional probability transfers by the relative
comparison. This is a statement about the indicated statistic. It does not
identify that statistic with the Hessian of a nonlinear conditional integral
or with the local density of a variable rotation on the finer mesh.

In an abelian group $\operatorname{Ad}_h=1$, and there is no mass. In a simple group $\operatorname{Ad}_h=1$
only for $h$ in the centre. A constant rotation by the centre does not
change the known links or any contractible loop.

<a id="lem-patch-integral"></a>**Rotation Hessian after normalised Wilson integration on
a resolved patch (`lem-patch-integral`).** Work on the unselected sequence and use the
straight reached mesh $i$ with a last chord step. Use the chart assumptions of
`lem-reached-joint`. The two held portions are the planar portions of `lem-mean`,
each connected. In mesh units let the gap have half-width $g\gg1$, patch side $R$
and $n\asymp R^2/g^2$ tangential cells. Take $g$ and $R/g$ bounded by fixed powers
of $b=i^\alpha$, with $R/g$ at least a positive power of $b$. As in the joint
comparison, choose $\alpha$ sufficiently small after these powers are fixed. Keep
the rest of the lattice, including all finer variables, integrated out.

Let $T$ be the two held link arrays. Let $h$ be the transport along one fixed
joining path between their tree roots. The other angular variables $z$ below
are the scaled, nonconstant cell averages of the linear transport in a based
log chart, including the two endpoint gauges of `lem-mean`. Use the outer
root frame for $z$. We first condition just on $T$, and then estimate the
joint Hessian in $(h,z)$ given $T$. Denote the true negative log conditional
densities by $S_T^0(h)$ and $S_T(h,z)$, respectively, relative to Haar in $h$
and Lebesgue measure in the scaled chart for $z$. The distinction matters:
$S_T^0$ includes integration over the nonconstant modes.

Let $N_0$ be the trace $N$ of `lem-mean` using just the two held portions,
and $D$ the conditional precision of $z$ given the two portions in the
linear reference law. With the tangent at $h$ taken along $h\exp(t\xi)$,
at a sample from the **normalised Wilson law** we have
$$
 \begin{split}
  (S_T^0)''[\xi,\xi]&=N_0\|\operatorname{ad}_\xi\|_{\rm HS}^2
                              +O(L^C\sqrt n)|\xi|^2,\\
  \min_v S_T''[(\xi,v),(\xi,v)]
                 &=N_0\|\operatorname{ad}_\xi\|_{\rm HS}^2
                              +O(L^C\sqrt n)|\xi|^2,              \tag{WH}\\
 c(n|\xi|^2+\|v\|_D^2)&\le S_T''[(\xi,v),(\xi,v)]
                          \le C(n|\xi|^2+\|v\|_D^2).
 \end{split}
$$
Here $L=1+\log i$, $N_0\asymp n$, and the joint second derivative uses
$z+tv$ with the above path in $h$. The estimates are simultaneous in all
directions outside probability $O_q(i^{-q})$ for every fixed $q$. Thus for
each prescribed $q$, outside a set of held data of probability $O_q(i^{-q})$,
they hold outside conditional mass $O_q(i^{-q})$, by applying the joint
statement with $2q$. This is not a lower bound at every angle on a compact
group.

*Coordinates at finite cutoff.* Use a tree on each held piece and one joining
path in the normal direction, taken from a column in the last cell. Include
the normal columns of the other path averages as well, leaving one non-tree
link in each further column. The remaining pieces of each column are attached
to the two trees. In tree coordinates the tree links are independent Haar,
independent of all based cycles, by gauge invariance with the root fixed. In
particular $h$ is Haar at this stage with the tree coordinates at the banks
held. The bank cycles at the common root are the first bank cycles $x$ and
the conjugates of the second bank cycles $y$ by $h$, written in scaled log
coordinates. The connector cycles give the linear path differences in tree
gauge. In this gauge take their cell averages modulo the common constant
and add the inner and subtract the outer scalar gauge potentials of `lem-mean`.
These are linear combinations of the based logs. They annihilate gradients
and express exactly the linear currents used to compute $D$. If $z$ denotes
these coordinates conjugated back to the outer frame, the common-root
coordinates are
$$
                       (x,\operatorname{Ad}_h y,\operatorname{Ad}_h z).
$$
The nonconstant variables are defined by this linear map of *based logs*.
This choice does not replace the log of a product by a sum of link logs in
the Wilson density.

Here are details ensuring the marginal is differentiable even when an
unobserved variable leaves the log chart. Take differences from the last
cell in the preceding linear map. For each other cell choose one pivot
column. Its coefficient in its own difference is the reciprocal of that
cell's column count, up to a choice of orientation, and it occurs in no
other difference. Before scaling, each new log is therefore of the form
$(l_c+m_c)/d_c$ with $l_c$ the pivot log, $d_c$ the count and $m_c$
independent of all pivots. In the exact finite-dimensional change of
variables translate each pivot log by $m_c$ in a smaller identity ball.
For a global version extend the other logs smoothly with a cutoff, clip
$m_c$ equivariantly at a small fixed radius, and flow for time one along
the constant vector $m_c$ in exponential coordinates multiplied by a
smooth radial cutoff inside the larger ball. Extend the vector field by
zero on the rest of the group. This gives a smooth diffeomorphism on each
pivot with smooth inverse, equal to the required translation when both
arguments are small. Its dependence on other coordinates is triangular.
Use the resulting group coordinates with the scaled logarithm and division
by $d_c$ near identity. One may equally pass to orthonormal mean-zero
coordinates. Use this same convention in the conditional density.

All linear maps just used and the inverse triangular map have norms bounded
by a fixed power of the graph size. For the endpoint gauges this follows
from projection in the restriction norm, the uniform lower bound and
polynomial upper bound on the restricted ambient Green matrix, and path
summation of gradients. In particular every fixed derivative needed through
order three costs only a fixed polynomial before scaling. The scaling
$\sqrt{X_i}$ makes all the logs and translations in the underlying group
chart small off negligible mass by `lem-single` and elementary fillings,
on reducing $\alpha$. The corresponding normal tail is negligible by
the polynomial bounds on the covariance. Thus pushing `lem-reached-joint`
through these coordinates compares the density of $(x,y,z)$ at the
common root with the ordinary joint normal density at tolerance $b^{-J}$
and negligible excess, for any required fixed $J$ chosen before $\alpha$.
The same holds when $z$ is omitted. The group coordinates outside the log
chart are kept in the integrals, not set to zero. There is no discontinuous
cutoff on the integrated variables.

The conditional densities in the statement are precisely these two
marginals evaluated after the indicated conjugations, divided by their
respective normalisers at fixed bank data. Tree transport has Haar law,
conjugation is orthogonal in the Lie algebra, and the Haar-to-log Jacobians
of the bank variables do not change with $h$. The marginal including $z$
already includes its coordinate Jacobian. Hence the normalisers make no
contribution to either derivative. This argument is for a single joining
transport and two otherwise disjoint held parts.

*Differentiating the integrated law.* Write $p$ for either common-root density
in the scaled coordinates, $p_0$ for its normal reference, and
$F=\log p-\log p_0$. For each required fixed $J_1$ we claim
$$
                   |\nabla F|+\|\nabla^2 F\| \le b^{-J_1}          \tag{WD}
$$
at the random coordinate, outside negligible mass, upon choosing sufficiently
large $J$ and then sufficiently small $\alpha$. A relative comparison of
probabilities by itself would not give (WD).

Indeed, for each multi-index of orders one to three, on the smaller chart,
$$
             \left\|p^{-1}\partial^\nu p\right\|_{L^d(p)}
                           \le C_d b^{C_0}
$$
for all fixed finite $d$, with $C_0$ independent of $d$. Use the last
[Wilson chord density](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1972)
before integrating. In changing a retained coordinate with the other
coordinates fixed, a link velocity in group units costs at most
$b^{C}/\sqrt{X_i}$, a second derivative at most $b^C/X_i$ and a third
at most $b^C/X_i^{3/2}$. These bounds hold also for the dependent pivots
by the smooth triangular change of variables, with tree links fixed.
Derivatives of its log Jacobian are polynomially bounded, since for the
pivot part it is a sum of one-pivot log Jacobians with uniformly bounded
inverse differentials in the pivot argument. A first derivative of a
chord exponent therefore costs at most
$C b^C \sqrt{X_i}\|V_e-Y_e\|$, where $Y_e$ is the last centre at that
link. The second and third derivatives cost at most a polynomial in $b$
times $1+\sqrt{X_i}\|V_e-Y_e\|$. All fixed moments of the scaled chord
are bounded conditionally on the preceding history by Haar integration
of the chord law. Only polynomially many links occur. Differentiate the
joint density at fixed preceding history, tree links and omitted cycle
variables. This is legitimate on the finite lattice by smoothness and
compactness with the last centres held fixed. Divide by the marginal
density and use conditional Jensen on the resulting density derivative
ratios. This proves the claim, including derivatives of the second
marginal which has integrated out *all* nonconstant transports.
The formulas for log derivatives and Hölder give the corresponding
third derivative bound for $F$. Constants may depend on $d$ but the
powers do not.

For clarity, here is the interpolation argument. Restrict to coordinate norm
at most $b^{C_1}$, with a fixed larger polynomial margin still inside the
scaled chart. Its complement is negligible by normal tails and the excess
comparison. The covariance and inverse covariance of the reference have
polynomial bounds, by the fundamental cycles and the pivot right inverse.
Choose $t=b^{-D_1}$ so small that translating by $2t$ in a unit direction
changes the reference density by a factor between $1/2$ and $2$ on this
set. For any fixed direction and any $|u|\le 2t$, an event $B$ in the
translated chart satisfies
$$
 \mathbb P_p\{w+u e\in B,\ |w|\le b^{C_1}\}
                 \le C\mathbb P_p(B)+O_q(i^{-q}).
$$
This follows by passing to the reference, translating, then returning.
The two-sided excess bound is used both times. At each of the finitely
many offsets $0,\pm t$ we have $|F|\le C b^{-J}$ off negligible mass,
by the excess tail bound. For the integral Taylor remainder we also need
the average of the third derivative on the segment. Its absolute value
on the larger chart is deterministically at most a fixed polynomial in
$i$ by the same chord calculation using the compact diameter in place of
a moment bound. Thus the translated-event estimate, integrated over the
level sets of its $d$th power, gives the same $L^d$ bound
$C_d b^{C_0}$ with negligible additive error, increasing $C_0$ to
include directional contractions. Use the translation bound at each
$u$, then integrate in $u$ by Jensen. For fixed $D_1$ the *normalised*
average on the segment is at most $b^{C_0+1}$ off negligible mass by
increasing $d$. This avoids a union bound over a continuum of offsets.

The symmetric second difference gives a bound
$C(b^{-J}t^{-2}+t b^{C_0+1})$ on the second derivative. The first
difference with symmetric offsets gives
$C(b^{-J}t^{-1}+t^2 b^{C_0+1})$ on the first derivative. Use coordinate
directions and normalised pairwise sums, then polarise. Dimension costs
only fixed powers. Choose $D_1$ sufficiently large for the requested
accuracy, then $J>2D_1+J_1$ with room for these powers. This proves
(WD). Reducing $\alpha$ after these choices is permissible because all
the exponents in the derivative bounds are in powers of graph size, not
of the external analysis radius used for the relative comparison.

The derivatives of the conjugated arguments along the paths defining
(WH) are bounded by a fixed polynomial times $|\xi|+\|v\|$ and its
square, respectively, on the same event (with the evident mixed term).
Apply (WD) with this polynomial and the inverse energy norms absorbed.
This compares both actual Hessians to the corresponding reference
Hessians at the **same observed values**. In particular any covariance
subtraction from integrating the other Wilson variables has already
been included.

*The covariance subtraction in the angular variables.* We give the calculation
in the reference coordinates. Let $N_1$ denote $N$ of `lem-mean` with all
nonconstant transports added on the outer side. Both $N_0$ and $N_1$ are of
order $n$, and the largest inverse canonical variance is at most $C L^3$.
Write $P$ for the full reference precision of $(x,y,z)$ at the common root,
$D=P_{zz}$, and define the scalar-in-colour maps
$$
       B=-D^{-1}P_{zy},\qquad A=-D^{-1}P_{zx}.
$$
At the sampled orientation use $x'=\operatorname{Ad}_{h^{-1}}x$.
Completing the square in $z$ at $h\exp(t\xi)$ gives
$$
 S^0_{\rm ref}(h\exp(t\xi))+\tfrac12\|z-m(t)\|_D^2+\mathrm{const},
 \qquad m(t)=By+\exp(-t\operatorname{ad}_\xi)Ax' .
$$
The determinant from integrating $z$ is independent of the angle. With
$r=z-m(0)$ the joint quadratic variation is therefore exactly
$$
 (S^0_{\rm ref})''[\xi,\xi]+\|v-m'(0)\|_D^2
                    -\langle r,m''(0)\rangle_D .                  \tag{WS}
$$
In particular minimising the joint Hessian in $v$ does **not** give the
Hessian of the marginal at every sample. The discrepancy here can be
estimated without paying for the size of the eliminated lattice.

In one colour the positive matrix
$$
 J=G_{xx}^{1/2} A^* D A G_{xx}^{1/2}
$$
has trace $N_1-N_0$ and norm at most $C L^3$. Indeed the difference of
the two $xx$ precision blocks, before and after eliminating $z$, is
$P_{xz}D^{-1}P_{zx}$. Use the trace identity of `lem-mean` for each block.
The positive difference is bounded by the full $xx$ precision, whose
whitened eigenvalues are the inverse canonical variances. Consequently
$\|Ax'\|_D^2\le C n$ outside negligible mass by diagonalising $J$:
the deviations at parameter $p$ are bounded by
$C(\sqrt{p\,\operatorname{tr}J\,\|J\|}+p\|J\|)$ per colour, by the
exponential moment of a squared normal. Use $p=L^2$. Conditionally on
$x',y$ in the reference law, $D^{1/2}r$ is an independent standard normal.
Thus $|\langle r,m''(0)\rangle_D|\le C L\sqrt n|\xi|^2$ simultaneously in
$\xi$ by polarisation on the fixed Lie algebra. The mean and concentration
in `lem-mean` applied to the two banks give the first line of (WH) with
error $O(L^C\sqrt n)$. These probability statements at the sampled frame
transfer by the joint excess bound. One can work at the common root, since
simultaneous conjugation preserves all norms and transforms the set of unit
directions onto itself.

Finally $\|m'(0)\|_D\le C\sqrt n|\xi|$ and
$\|\operatorname{ad}_\xi\|_{\rm HS}^2\ge c|\xi|^2$ on a compact simple
Lie algebra. Hence (WS) dominates $c(n|\xi|^2+\|v\|_D^2)$ by the triangle
inequality, and has the matching upper bound. For a semisimple product
apply this argument to each simple ideal with its own invariant metric.
There is no such lower bound on a continuous central Lie algebra.
The error from (WD) can be made smaller than any prescribed inverse
power of $b$ times $|\xi|^2+\|v\|_D^2$. Minimising the two perturbed
squares as in the Schur calculation below proves (WH). $\square$

*Meaning of the nonconstant energy.* For regular side-$g$ square cells and
zero-mean coordinates, one also has
$$
           \|v\|_D^2\ \ge\ c\sum_{c\sim c'} |v_c-v_{c'}|^2
                         \ \ge\ (c/n)\sum_c |v_c|^2 .              \tag{WP}
$$
Indeed take an ambient minimum-energy lift with zero bank cycle variations
and prescribed transport differences. Its norm is $\|v\|_D$. The tangential
links on the two banks are gradients. For two adjacent cells subtract a
common constant one-form in a surrounding box of side $C g$. This is a
gradient locally and leaves the difference of the two transports unchanged,
including the two endpoint terms. The squared norm of the remaining links
on the row in that box is at most $C g$ times the ambient gradient energy
there by Poincaré and the trace bound. For the direct path difference use
Cauchy-Schwarz on $O(g^3)$ links with coefficients $O(g^{-2})$. For the
two endpoint differences use the one-sided trace and mean subtraction in
the upper bound of `lem-mean`, now on the restricted gradient links after
subtracting the same constant. Thus the squared difference costs at most
$C$ times the energy on this box. Sum with bounded overlap and use discrete
Poincaré on the square array for the last inequality. In unscaled angular
variables the nonconstant term therefore controls $X_i$ times the sum of
squared neighbouring differences. Since $n\ll X_i$ in the chart, it controls
the sum of squared unscaled deviations from the common angle as well.

*Boundary of this result.* The integrated variables above can comprise
the whole complement of the patch. No exterior field was fixed in (WH).
The comparison is for the normalised angular law given the two specified
bank records at the **same** reached level. A further conditioning on a
finer record or on all the other angular blocks changes the Hessian.
A union bound gives simultaneous validity of the individual marginal
statements on polynomially many eligible patches. It does not identify
the Hessian of their joint conditional law. Also the high-probability
estimate at the sample is not the global chart bound in `lem-density`.

<a id="lem-fine-angular"></a>**Conditioning on the finer bank data (`lem-fine-angular`).**
The preceding calculation can be extended to an angular marginal given the
finer data on a patch. It is important here to compare the *score*, as well
as the Hessian, before dropping auxiliary observations.

Use a flat square with two available spatial portions of depth comparable
with its side $R$ and a gap of width $2g$, now in physical units. Let
$s=g/a_i$ be a small fixed positive power of $i$, and $d=R/g$ a sufficiently
small fixed positive power of $s$. Rounding factors do not matter. The
order of choices is to fix the exponents in $s$ first and then take the
power of $i$ in $s$ sufficiently small for the Wilson estimates. Use a
finer index $m>i$ with $m-i=O(\log i)$, and let $\mathcal D$ contain the
$V_m$ spatial links on the two portions and the spatial reconstruction
seeds. It may include the surrounding $V_m$ links up to a distance
$o(a_i s^{1/40})$ from those same portions. Take $D$ in this paragraph
only for the conditional precision, not the patch size. We use the
unselected law of the same Wilson history as in `lem-patch-integral`.

Make two rectangular patches $T_-,T_+$ at level $i$, thickening each
portion by $H=\lceil s^{1/40}\rceil$ in all directions. Write $T$ for the
two complete arrays. Put a tree root on each spatial portion with room
for the spatial comparison. Use the tree connector $h$ of
`lem-patch-integral` with the held trees extended up to the two ends
of the crossing. Let $U_\pm$ be the comparison gauges at the roots from
the [spatial reconstruction](../Archive/06-Spatial-reconstruction/YM4_Spatial_Proxy.md)
started at $V_m$. They use the chosen seeds and the history **strictly finer**
than $i$ in the root patches. For this assertion the boundary with the
finer variables is between $V_i$ and the input of the step producing
$V_i$. Use the compact frame coordinate
$$
                            h_* = U_-^{-1}h U_+ .
$$
One may work with its adjoint on the quotient. In addition to $h_*$ we
allow the smooth nonconstant transport coordinates $z_*$ specified below,
in the comparison frame of the outer root.

Let $S_{\mathcal D}^0$ be the negative log conditional density of $h_*$
and $S_{\mathcal D}$ that of $(h_*,z_*)$, with everything else integrated,
including $T$. There are $n\asymp d^2$ angular cells. For some fixed $C$,
$L=1+\log i$, at the sampled coordinates, simultaneously in the directions,
$$
 \begin{split}
 (S_{\mathcal D}^0)''[\xi,\xi]
   &=N_0\|\operatorname{ad}_\xi\|_{\rm HS}^2
          +O(\sqrt n L^C)|\xi|^2,\\
 \min_v S_{\mathcal D}''[(\xi,v),(\xi,v)]
   &=N_0\|\operatorname{ad}_\xi\|_{\rm HS}^2
          +O(\sqrt n L^C)|\xi|^2,\\
 S_{\mathcal D}''[(\xi,v),(\xi,v)]
   &\ge c L^{-C}\left(n|\xi|^2+\|v\|_D^2\right).
                                                         \tag{WF}
 \end{split}
$$
Here $N_0\asymp n$ is the two-bank trace at level $i$ with thickness $H$.
The exceptional probability is smaller than every fixed inverse power of
$i$ under the joint law. As in (WH) this also gives the conditional statement
off negligible finer data. The result concerns the indicated local marginal,
without fixing a surrounding exterior field. We detail the estimates because
conditioning more finely is not in general monotone for a log Hessian.

*Choice of the nonconstant coordinates.* Work in mesh units at $i$.
Use a square grid of side-$s$ cells on the opening. In each choose the same
translated smooth nonnegative profile of sum one supported strictly inside
the cell, with differences of order $j$ bounded by $C_j s^{-2-j}$.
For adjacent cells form the current going across with the first profile
and back with the second. Complete the current in each bank by translating
one profile to the other along the displacement of their centres. Spread
each return over normal distances between $s/4$ and $s/2$ into the bank
with smooth weights of sum one. Concretely take the weighted sum of
rectangular paths with those crossing locations and return depths.
The straight sides extend to the return depths. This makes a closed spatial
current of diameter $O(s)$ with coefficients $O(s^{-2})$ and first and
higher differences gaining the corresponding powers of $s^{-1}$. Use
boxes with spare room for these paths. Let $l$ be the array of these
currents, oriented in the same sense as the differences $D_g$ on the cell
grid. Use mean-zero coordinates with currents
$$
                  Z=(D_g^* D_g)^\dagger D_g^* l .
$$
The dagger inverts only on the constants' orthogonal complement.
With the banks zero, $Z$ gives precisely the centred weighted averages
of the normal transports. In general it includes the return terms in the
banks, which is part of the definition of this coordinate. Apply the
currents to scaled fundamental cycle logs at the inner root, and put the
answer in the outer frame as before, then conjugate by $U_+^{-1}$ to
get $z_*$. The same pivot construction works: in cell differences from
the last cell the crossing coefficients are just the cell profiles, so
choose one pivot of weight at least $c/s^2$ per other cell.

In the current norm $\|f\|_G^2=(f,G_0 f)$ the Gram matrix of $l$ has
bounded operator norm. Near pairs are bounded by integrating the kernel
$C(1+|x|)^{-2}$ on a three-dimensional box with the indicated coefficients.
For distances $t\gg s$ subtract the constant in both slots of the Green
kernel, since each current has sum zero in each direction. This gives
$C(s/t)^4$, summable on the two-dimensional array. The squared row norms
of $(D_g^*D_g)^\dagger D_g^*$ are bounded by $C(1+\log d)$: expand the
diagonal of the inverse grid Laplacian in cosine modes, with squared
entries $O(1/n)$ and nonzero eigenvalues bounded below by
$c(j_1^2+j_2^2)/n$. Thus $\sum_c\|Z_c\|_G^2\le C n L$.

The two-bank bounds of `lem-mean` apply to thickness $H$ for $N_0$
without the transport correction. The cutoff is constant throughout
each thick bank, and $H=o(s)$ leaves the same distances for the kernel
bounds. Thus the norm of the inverse Gram matrix of the two families
of separately whitened bank currents is $O(L^3)$. For $Z$, the proof
of (WP) applies with the smooth weights and bounded-length returns,
by the same trace estimate for a box of side $O(s)$. Conversely the
unit bumps inside the opening of `lem-mean` realise any prescribed
mean-zero averages with energy at most $C\sum v_c^2$. Thus
$c/n\le D\le C$ in operator order, and the two coefficient maps in
the conditional mean of $Z$ given the banks, on separately whitened
inputs, have squared Hilbert-Schmidt norms at most $C n L^C$ by the
Gram bounds. In (WS) it now suffices to use
$\|Ax'\|_D^2\le C n L^C$ with arbitrarily high probability by the normal
moment estimate. The logarithmic loss gives the last line of (WF)
instead of the constant in (WH).

*Smoothing the bank currents.* Write $\mathcal A_\pm$ for the two spaces of
cycles in the thick banks, with the above current norm. Their inner product
matrix in separately orthonormal bases has off-diagonal block $C_{-+}$.
Take $l_0=s^{1-\delta}$, $\delta=1/32$. There are contractions up to
$1+O(s^{-c})$, denoted $J_\pm$ on these two spaces, whose images are
spatial currents on the available portions with a margin of order $l_0$.
For a unit bank current $f$, and $w$ either a unit current of the
opposite bank or one of the elementary smooth return currents in $l$,
they satisfy
$$
      |((1-J_\pm)f,w)_G|\le C d^C s^{-c},\qquad
      \|J_\pm f\|_{\ell^2({\rm links})}\le C l_0^{-1/2}.
                                                               \tag{J1}
$$
A separate estimate used below is
$$
  \sum_j\|J_\pm f_j\|_{\ell^2({\rm links})}^2
                      \le C (ds)^3 l_0^{-4}                   \tag{J2}
$$
for an orthonormal basis $f_j$. The following construction gives all
three estimates.

Push the spatial components of the current to $t=0$ by summing in time.
Regard each resulting link as the oriented uniform line measure along
that link. The resulting spatial current is closed, by summing the lattice
divergence. Shrink it about the centre of the bank by a homothety of ratio
$1-C_0 l_0/(ds)$, using the pushforward of vector measures (including
the factor for line length). Take $C_0$ fixed large. Convolve with a smooth
unit-mass nonnegative bump of radius $l_0$. Take fluxes through the unit
dual faces of the spatial grid. Flux conservation gives exactly a lattice
cycle. All these operations fit inside the bank with the stated margin.
For (J2), evaluating one output coefficient pairs $f$ with a spatial
array of size $O(l_0^{-3})$ and first differences $O(l_0^{-4})$, constant
through the time range of $f$. Extend it in time by a cutoff of width
$l_0$. Its squared ambient gradient norm is $O(l_0^{-4})$, so Bessel
and the output count give (J2).

Here are details of the near contraction; mere boundedness with a fixed
factor would not suffice. Denote spatial frequency by $p$ and temporal
frequency by $u$, using centred link phases. The ambient inverse symbol
has leading term $c_0(|p|^2+u^2)^{-1}{\rm Id}$ on closed currents,
with relative error $O(|p|+|u|)$ and uniform ellipticity. Equivalently
one can use the transverse inverse with a gauge term chosen to have
this scalar leading symbol. Write $F(p)=\widehat f_{\rm sp}(p,0)$.
For $|p|\le 2l_0^{-1/2}$, $|u|\le l_0^{-1/4}$,
$$
 |\widehat f_{\rm sp}(p,u)-F(p)|\le
       C |u| H^{3/2}\left(\sum_t|\widehat f_{\rm sp}(p,t)|^2\right)^{1/2},
$$
where the right side uses only spatial Fourier transform. Thus its
norm in the inverse-symbol weight on this region is at most
$C H^{3/2}l_0^{-1/8}\|f\|_G$, by ellipticity and Plancherel.
The omitted fraction of $\int_{\mathbb R}du/(|p|^2+u^2)$ at each such
$p$ is $O(l_0^{-1/4})$. Consequently the low-frequency norm of $F$ in
the continuum trace weight $c_0/(2|p|)$, with Fourier measure $dp/(2\pi)^3$,
is at most $(1+O(s^{-c}))\|f\|_G$. The temporal component of $f$ was
dropped only in the positive leading quadratic form.

Embedding as line measures multiplies each component by its sinc factor.
The homothety preserves the continuum trace norm by change of variables
in three dimensions. The convolution multiplier has modulus at most one.
For the final fluxes, the zero alias of the Fourier transform has the
factors for face averaging, also of modulus at most one. The spatial
lattice trace weight on $|p|\le l_0^{-1/2}$ is bounded above by
$(1+O(l_0^{-1/4}))c_0/(2|p|)$, by splitting the temporal integral at
$l_0^{-1/4}$ and using ellipticity outside. The other aliases and the
high-frequency part are negligible to every power of $s$: the Fourier
transform of the original line measure is bounded by a polynomial in
$ds,H$ times $\|f\|_G$ by Cauchy-Schwarz, while the bump multiplier
is $O_j((1+l_0|p|)^{-j})$ for every $j$. The singularity $1/|p|$
is integrable. This proves the claimed near contraction. Keeping the
bump and using $\sup |p|\,|\widehat{\rm bump}(l_0p)|^2\le C/l_0$
proves the second inequality of (J1).

For its first inequality pair with $a=G_0 w$. In a fixed enlargement of
the input bank the differences of $a$ of orders $j=0,1,2$ are bounded by
$C s^{-1-j}$. For the opposite bank this follows by cutting off the
representing Green column at distance $c s$ as in `lem-mean`. For a
smooth return current move spatial differences to the coefficients and
sum the Green bound. The return current is supported at $t=0$; a second
normal difference need not have the claimed bound there. In this case
only spatial differences are used at $t=0$, and normal variation is
estimated as follows. The first normal difference is at most
$C s^{-2}\log(2s)$ by summing the first Green difference on the row.
A logarithmic loss here is harmless.

Moving the original current to the row changes the pairing by at most
$C(ds)^{3/2}H^{3/2}s^{-2}\log(2s)$. In fact each spatial edge sweeps a
strip of at most $C H$ plaquettes and the remaining vertical links cancel
by closedness on each column. Use the bound on $da$ and sum the absolute
coefficients by Cauchy-Schwarz. To control the spatial operations, extend
the spatial values of $a$ smoothly at unit scale by a cardinal partition
of unity reproducing affine functions, with first and second derivatives
bounded by $C s^{-2},C s^{-3}$. One may convolve the piecewise multilinear
interpolant with a symmetric unit bump and correct the resulting
$O(s^{-3})$ errors at the lattice points by disjoint smooth bumps. Replacing
the discrete sums by integrals against this extension costs at most
$C s^{-2}$ times the first norms of the input and output currents, by
unit displacement. For the output one can equivalently compare the
dual-face quadrature with the volume integral by Taylor expansion on each
unit cell. For precision, the face-to-volume discrepancy of the smooth
current in its normal coordinate has zero first moment and is bounded in
summed absolute value by $C l_0^{-2}\|f\|_1$ by the bump derivative bounds.
Multiplication by $\|a\|_\infty\le C/s$ keeps this error within (J1).
For the remaining continuous pairing, pull the homothety and convolution
back to the smooth reading. Its change has size $C l_0/s^2$ and first
derivative $C l_0/s^3$, including the line-length factor. Extend the
resulting line averages in time and cut off outside the bank with a
margin of order $s$. The gradient second norm in four dimensions is at
most $C d^C l_0/s$. Duality with $f$ proves (J1). All losses here are
negative powers of $s$ times fixed powers of $d$.

*Which directions have to be measured.* The off-diagonal block $C=C_{-+}$
has trace norm bounded by a fixed polynomial in $d$, independently of $s$.
Indeed multiply the cross kernel by two smooth cutoffs supported in disjoint
spatially enlarged patches, with margins $c s$, and rescale both arguments
by $s$. After extracting $s^{-2}$ the kernel has differences of each fixed
order bounded in scaled units by the Green estimates. Expand on a doubled
box by discrete Fourier series in the two arguments. Summation by parts
gives coefficients bounded by $C_j d^{C_j}(1+|n|+|m|)^{-j}$ for a fixed
$j>12$. Each mode, restricted to a bank, is a functional of norm at most
$C d^C s(1+|n|)$ by extending with a cutoff of width $s$ and taking its
four-dimensional gradient norm. The two factors of $s$ cancel $s^{-2}$
and the rank-one series is absolutely summable in trace norm.

Take a singular pair $f_j,g_j$ with value $\rho_j$. Since $C g_j=\rho_j f_j$,
(J1) and near contraction give
$$
 \rho_j^2\|(1-J_-)f_j\|_G^2
       \le C d^C s^{-c}(\rho_j^2+\rho_j).
$$
Use $\|f-Jf\|^2\le 2\langle f,f-Jf\rangle+O(s^{-c})$ on the real
unit sphere. The sum at right is small by the trace norm bound. Apply
the same proof to $J_+$. As $(1-\rho_j^2)^{-1}\le C L^3$ by the
two-bank estimate, the matrix of the cross quadratic statistic of
`lem-mean` changes by $O(d^C s^{-c'})$ in Hilbert-Schmidt norm if both
families of input currents are replaced by their $J$ images. Indeed its
singular coefficients are $\rho_j/(1-\rho_j^2)$; replace one side at a
time and use the bounded operator norms. For a bilinear reading on the
joint normal vector, the centred $L^p$ error is bounded by a constant
times this Hilbert-Schmidt error by the quadratic moment inequality,
and its mean error by the same error times $\|C\|_{\rm HS}$. There are
only a fixed number of colour entries. These bounds on the whole matrix
allow any common-root conjugations, including random ones.

The conditional mean of $Z$ is also approximated this way. For a single
smooth return current $w$, put $u=P_{\mathcal A_-} w$ in the current
inner product. Then
$\langle u,u-J_-u\rangle_G=\langle w,u-J_-u\rangle_G$.
By (J1) and near contraction,
$\|(1-J_-)u\|_G\le C d^C s^{-c'}$. For the simultaneous projection
onto the two banks write it as $v_-+v_+$ with
$v_-=P_{\mathcal A_-}w-Cv_+$ and the corresponding second equation.
The Gram inverse bound controls $\|v_\pm\|$ and the preceding singular
pair estimate controls $(1-J_-)C$ and $(1-J_+)C^*$. Thus both projected
pieces separately have the same type of error. Forming $Z$ from $l$
costs only another power of $d$. This controls the two terms in the
conditional mean separately, a necessity when differentiating one
frame. By `lem-reached-joint` all the resulting estimates with a small
fixed power loss hold off negligible probability for the Wilson readings.
Here and below choose the power of $s$ in $d$ small after the finitely
many losses $d^C$ are fixed.

*Using the finer bank observations.* A smoothed spatial cycle from (J1)
is now supported with room for the spatial reconstruction from $\mathcal D$.
Read its linear combination of scaled based logs in the reconstructed
bank with the same rooted paths. In the true bank it is evaluated in
the comparison frame $U_\pm$. The paths use only the spatial portion;
one may choose a tree on its spatial slice first. To compare the
readings, use the linear link discrepancy in the common tree frame as
in [the spatial sum estimate](../Archive/06-Spatial-reconstruction/YM4_Spatial_Proxy.md#spatial-smeared-currents).
For clarity let $B$ be a fixed multiple of $ds$ in the
[local sum bound (1)](../Archive/04-Wilson-RG/YM4_RG_Local_Sums.md).
For coefficients $w$ the error has fixed even moment norm at most
$$
 C_p i^{\delta_1/10} B^{3/40}\|w\|_2
      + C_p B^{C} i^{-c_0}(1+\|w\|_1).
$$
Indeed the discrepancy is local in the finer history, covariant at the
initial site, and before scaling is bounded with moment norm
$C_p i^{\delta_1/10}/\sqrt{X_i}$ by the spatial recursion. Use the
local sum estimate on its linear part. The path and log errors are
quadratic in the small link discrepancies and true tree-gauge logs,
summed over polynomially many terms. After scaling they retain a
negative power of $i$ by the strength lower bound and high moments.
The spatial recursion starts with zero discrepancy in the observed
$V_m$ variables, and all intermediate comparisons are on that same
Wilson history. If necessary extend the spatial calculation outside
the observed portions for purposes of estimating its law; none of its
kept links use that extension.

By (J2) and Minkowski in $L^{p/2}$ the second norm of the vector error
over a bank basis has $p$-norm bounded by
$$
 C_p i^{\delta_1/10} B^{3/40}(ds)^{3/2} l_0^{-2}
                       +C_p B^C i^{-c_0}.
$$
The exponent in $s$ in the first term, before $d$ and $i^{\delta_1/10}$,
is $3/40+3/2-2(1-1/32)<-1/3$. The true smoothed vector has moment
norm at most $C_p d^C s^{3\delta/2}$ outside negligible mass: its
squared expectation in the reference is bounded by the sum of the
squared current norms, at most $C(ds)^3 l_0^{-3}$. To see the latter
bound use the Fourier representation in (J1). A single Fourier coefficient
before the bump has squared norm as a functional at most
$C(ds)^4 (|p|+(ds)^{-1})^2$ by a cutoff of width $ds$.
For the sharper bound use instead a time cutoff of width
$\min(ds,1/|p|)$, constant over the bank thickness, giving
$C(ds)^3 (|p|+(ds)^{-1})$ when $|p|\le l_0^{-1/2}$.
Bessel, integration against $C/|p|$ times the squared bump multiplier,
and the negligible high frequencies give the claim. Higher moments
follow by the normal moment bound and then transfer in probability.
Thus products of the two vector readings are still approximated to
a negative power. First take $s=i^\gamma$ with $\gamma$ sufficiently
small for the polynomial chart and the Taylor loss, then
$\delta_1\ll\gamma$. Together with the preceding current estimates
this approximates the complete two-bank score matrix and both
conditional-mean terms by functions of the finer data to error $s^{-c}$
off negligible mass, for some $c>0$. In making this assertion the
true variables are expressed in their respective comparison frames.
The approximating variables use no comparison gauges.

*Conditional scores and dropping $T$.* Write $\mathcal B=(T,\mathcal D,U_-,U_+)$.
Let $w$ denote either $h_*$ alone or $(h_*,z_*)$, and $S_{\mathcal B}$ the
negative log conditional density of $w$. The posterior kernel of
$(\mathcal D,U_-,U_+)$ given $V_i$ can be replaced, in integrated variation,
by one depending only on $T$, with negligible error. Indeed the nested paths
and auxiliary variables at the roots and all the requested finer observations
fit inside the two patches with margins comparable to $H$. Apply the local
history comparison of `lem-sampler-cut` with a strictly smaller positive
power of $i$ for the margin, retaining the intermediate variables as in
[conditional localisation of the histories](../Archive/04-Wilson-RG/YM4_RG_Local_Sums.md#conditional-localisation-of-the-histories).
The histories are drawn down from $V_i$ before the comparison frames are
computed. No conditioning on favourable finer link values is used in this
replacement.

Let $p_T(w)$ denote the **actual** conditional density given the two
banks, expressed in the frames specified by $\mathcal B$. First compare
the conditional law given $\mathcal B$ with this density, before any
quadratic comparison. Their joint variation with the true base law of
$\mathcal B$ is negligible: append the local kernel to $T$, then replace
its marginal by the true one at the same variation cost. On the central
chart both conditional log densities have deterministic polynomial bounds
in $i$ on angular derivatives through order three. For the true refined
conditional law, fix the complete strictly finer history first. The
comparison gauges and $\mathcal D$ are then fixed, and the last independent
chord law still applies. With bank links fixed, vary $h$ by a tree link
on the connector and adjust the non-tree links, or vary the pivots for $z$.
All first three derivatives of the maps and log Jacobians cost fixed
powers of $i$, by the compact construction above. Here even a cost
$X_i$ per changed link is allowed. The same deterministic bounds hold
after integration by the conditional density derivative formulas, since
positive integration preserves bounds on derivative ratios. Conditioning
uses a normaliser independent of the angular argument. This reasoning also
gives the bounds for $p_T$.

Consequently the angular scores and Hessians of the two **Wilson** laws
agree up to every inverse power of $i$ outside negligible probability.
To see this take the symmetric finite differences in (WD) now at a step
$i^{-P}$ with $P$ larger than the deterministic derivative powers plus
the desired accuracy. On all these translates the density changes by
at most a factor two for either law, by the first derivative bound and
invariance of Haar measure for the angular translates. The variation
error is smaller than every inverse power so the log ratios at the finitely
many offsets can be taken smaller than $i^{-4P}$ outside negligible
probability, even after summation over coordinates. The third derivative
bound controls the Taylor remainder. We use only the interior chart with
the margins specified above. It is important to do this comparison first:
the polynomial cost in $i$ for an unscaled rotation cannot be charged
against the fixed power in the quadratic comparison. For $p_T$ the tree
argument of (WD) now gives the score and Hessian of (WS), with the
two rotations $U_\pm$ inserted. Uniformity in the conjugations follows
from the estimates in the common-root coordinates.

At the sampled $w$ this proves the joint and marginal bounds with
$\mathcal B$ fixed, with logarithmic losses in the joint lower bound.
In addition the angular score of $S_{\mathcal B}$ is within $s^{-c}$
in ordinary Euclidean norm of a function of $(\mathcal D,w)$ outside
negligible mass. Indeed in the two-bank term the only angle-dependent
part is the contraction of the cross matrix with $\operatorname{Ad}_{h_*}$.
In the square of (WS) one needs just the two terms of the conditional
mean, $D$ and the observed $z_*$. The derivative of the rotated term
is a Lie bracket with the same linear reading. Substitute the spatial
estimates just proved. The relevant norms of the conditional means
and the sampled residual cost at most a polynomial in $d,L$ by the
Gram and precision bounds. Decrease the power of $s$ in $d$ once more
if necessary. This gives the asserted approximation for the whole score,
not just for a fixed direction. The estimator may be clipped at a fixed
polynomial in $i$.

At fixed $\mathcal D,w$ differentiate the remaining mixture with its
posterior law of $\mathcal B$. In the indicated tangent directions one
gets
$$
 S_{\mathcal D}''=\mathbb E[S_{\mathcal B}''\mid\mathcal D,w]
   -\operatorname{Cov}(\nabla S_{\mathcal B}\mid\mathcal D,w).       \tag{WC}
$$
The covariance has operator norm at most the posterior mean squared
distance of the score to the preceding estimator. Outside negligible
$(\mathcal D,w)$ mass this is $O(s^{-2c})$. Indeed on the good set
the pointwise bound applies, and the posterior probability of the bad
set is smaller than any required power by Markov at a higher power.
The deterministic polynomial bounds absorb its contribution. The same
argument applies to the posterior expectation of the Hessian. In (WS)
the posterior variation of the coefficient $m'(0)$ is also $O(s^{-2c})$
in mean square for a unit direction, by the same conditional-mean
approximation. Thus minimising the posterior mean of the square costs at
most $O(s^{-2c})$ above its pointwise minimum. The remaining error is
absorbed in the displayed bounds since $\|v\|^2\le C n\|v\|_D^2$ and
$d$ is a sufficiently small power. This proves (WF). $\square$

*Scope.* This controls a normalised finite-patch conditional integral
with the two fine portions held and the exterior integrated. The extra
level-$i$ observations have been removed. The connecting paths at level
$i$ pass through the gap and need not be contained in the retained
$D_i$ of `est-graded`. They are coordinates of the original limiting
sequence. To use this statement in that argument one still has to
identify the corresponding coordinates of the joint graded density,
or retain these observations in its construction. In particular (WC)
does not bound the Hessian after further conditioning on the rest of
a macroscopic angular array. It is an averaged exceptional-set result,
not global uniform convexity of an extension.

<a id="lem-angular-window"></a>**Uniformity in the common rotation.**
For the marginal $S_{\mathcal D}^0$ the sampled statement (WF) has a
uniform version on each posterior well. There is a centre $\widehat h$
determined by $\mathcal D$, unique modulo $Z(G)$, such that for each
fixed $q$ the following holds outside a set of finer data of probability
$O_q(i^{-q})$. The union of the balls
$$
        d(h_*,\widehat h Z(G))\le C_q\sqrt{\log i/n}
$$
has conditional mass at least $1-O_q(i^{-q})$, and throughout these balls
the first estimate of (WF) holds, with a possibly larger constant.
The assertion is for the actual fully normalised marginal in that calculation.

*Proof.* In the comparison frames write $M_{\mathcal B}$ for the two-bank
coefficient matrix, so the quadratic conditional density in $h_*$ is
proportional to $\exp(-\langle M_{\mathcal B},\operatorname{Ad}_{h_*}\rangle)$.
It has no dependence on the nonconstant modes, which have been integrated
out. Write $\widehat M$ for the finer estimate of the entire matrix in
`lem-fine-angular`. With probability outside negligible mass,
$$
 \|\widehat M-M_{\mathcal B}\|\le s^{-c},\qquad
 \inf_{h_0}\|\widehat M+N_0\operatorname{Ad}_{h_0}\|
                       \le C\sqrt n\, L^C .
$$
The second bound follows by rotating to the true common root at the
sample, using `lem-mean` and orthogonality, then forgetting the rotation.
The infimum condition depends only on $\mathcal D$.
Let $\nu_{\mathcal D}$ be the normalised angle law with coefficient
$\widehat M$. The joint law of $\mathcal D,h_*$ has excess against
$P_{\mathcal D}\nu_{\mathcal D}$ at tolerance $O(s^{-c'})$ of negligible
mass. Indeed first make the local history replacement used for (WC).
Clip the relative comparison for the two bank cycles, condition on the
banks and pass through the common frame kernel. Conditional normalisers
change the relative tolerance by at most a fixed factor. Undo the clipping
at integrated negligible cost. Finally the uniform difference of the two
exponents at fixed $\mathcal B$ is bounded by $C s^{-c}$ outside negligible
base mass. This changes the conditional densities by at most that order
relatively, including the normalisers. The new conditional density
depends only on $\mathcal D$, so averaging over $\mathcal B$ proves the
claim. This argument compares the normalised densities before any use of
their derivatives.

For fine data satisfying the infimum condition the proxy potential has a
unique minimum on the quotient, since after division by $N_0$ and a
translation it is $o(1)$ in $C^2$ from $-\operatorname{tr}\operatorname{Ad}$.
This latter function has its unique minimum on the quotient at identity
and a positive Hessian there. Use the minimum as $\widehat h$.
On a fixed neighbourhood the increase of the potential is between
$c n$ and $C n$ times squared distance from the minimum, and outside it
the increase is at least $cn$. Haar integration gives the required
concentration for the proxy, then for the original law by the excess
bound and disintegration. Use a higher probability power before
disintegrating.

On the displayed balls enlarged by $n^{-1/2}$, the proxy density is
bounded below by an inverse power of $i$ depending on $q$. The true
conditional log density has deterministic polynomial bounds through
third order by the last-chord differentiation in `lem-fine-angular`,
also after dropping $T,U_\pm$. If a directional Hessian violated twice
the error bound of (WF) anywhere in these balls, it would violate the
original bound on a ball of inverse polynomial radius in a fixed
translated frame. That ball has inverse polynomial proxy mass since
the group dimension is fixed. It therefore has inverse polynomial true
mass except on negligible finer data by the two-sided excess estimate.
This contradicts the conditional exceptional probability in (WF) at a
sufficiently high power. Equivalently disintegrate the bad event of
(WF) against the proxy and use its lower density directly. A finite
basis and polarisation suffice. $\square$

On the quotient, in exponential coordinates about $\widehat h$, the
extra first derivative from coordinate acceleration is $o(n)$ on the
same window. Indeed a minimum of the true potential lies inside the
window for large enough $C_q$ outside exceptional data: on its boundary
the comparison with the proxy is pointwise by the same small-ball
argument applied to the log density, using its polynomial first derivative
bound. Integrate the Hessian from that minimum. The log Jacobian of the
chart has bounded second derivatives. Thus the restricted common-angle
density is strongly log-concave on this ball in ordinary coordinates.
This last conclusion is local to a well. A global convexity claim on
the compact group would contradict periodicity.

<a id="lem-angular-extension"></a>**An extension for the normalised patch integral.**
There is also a version of (WF) useful when uniform convexity is needed.
This time one replaces the patch law at negligible *integrated variation*
cost. We give the construction because small integrated excess alone would
only allow dropping a fixed-power error if one replaced the entire density
by its quadratic reference.

On the adjoint quotient put $h_*=\widehat h\exp(q/\sqrt n)$ and
$$
      u=D^{1/2}(z_*-\widehat m(h_*)),\qquad
      \widehat m(h)=\widehat m_++\operatorname{Ad}_{h^{-1}}\widehat m_- ,
$$
where the two terms are the finer estimates of the separate conditional-mean
terms in (WS). The angular variables refer just to this patch. The translation
in $z_*$ contributes no Jacobian. For all but negligible finer data one can
use an extended potential on the entire $(q,u)$ space whose Hessian is
$$
     \operatorname{diag}\left((N_0/n)\operatorname{ad}^*\operatorname{ad},1\right)
           +O_{\rm op}\big(n^{-1/2}L^C+s^{-c'}\big).              \tag{WE}
$$
The first block uses the Hilbert-Schmidt metric on endomorphisms. The
law in the original coordinates, using the inverse map in the central
chart, agrees in integrated variation up to negligible error. Outside
the chart use any probability kernel to return to the original variables.
This construction estimates the marginal joint law of all patch angles,
not the remaining conditional kernel of the free fields at those angles.

*Extending the small log error before conditioning.* In the common-root
comparison (WD) we can replace the integrated graph density on its central
log chart by the normal density times $\exp(F_*)$ with
$\|F_*\|_{C^2}\le b^{-J_2}$ for any required fixed $J_2$. This means
equality of the unnormalised densities on a set of overwhelming mass
under both laws. The following argument supplies the uniformity, using
the chord representation of that marginal.

In the notation of (WD) put $Z=\max_e \sqrt{X_i}\|V_e-Y_e\|$ over the
graph. The chord tail gives $\mathbb E\exp(2Z)\le b^{C}$ by summing
over the graph. Except on negligible marginal mass,
$\mathbb E[\exp(2Z)\mid w]\le\exp(b)$ by Markov. At such a point $w$,
the third derivatives of the marginal log density are bounded by a
fixed polynomial in $b$ on an entire ball of radius $b^{-P}$ for
sufficiently large fixed $P$. Indeed use the same latent integration
variables as in (WD). For displacement $v$ in this ball the log
ratio of the joint integrands in the common variables is bounded by
$b^C |v|(1+Z)$ by the scaled derivative bounds, and derivative ratios
through order three are at most $b^C(1+Z)^C$. On $Z\le 2b$ the first
bound is small for $P$ large. On $Z>2b$ the conditional exponential
moment absorbs both bounds, with an exponentially small remainder.
The denominator in the marginal ratio is bounded below by the first
part. Differentiate the resulting integral through order three.
No covering of the high-dimensional ball is required. The same bound
holds for $F$ after subtracting the reference logarithm.

Take the good set where these estimates and (WD) and the value estimate
hold, with the value and first two derivative errors much smaller than
$b^{-J_2-3P}$. Its complement has negligible reference mass too, by
the relative comparison. For $\rho=b^{-P}$ take a smooth cutoff equal
to one on this set, supported within $\rho$ of it, with derivatives of
orders $j=1,2$ bounded by $b^{C}\rho^{-j}$. One can convolve the indicator
of its $\rho/2$ neighbourhood with a product bump supported in a ball
of radius $\rho/4$, using coordinate widths $\rho/(4\sqrt{\dim w})$
and absorbing the dimension in the polynomial. Taylor's formula bounds
the derivatives of order $j\le2$ of $F$ throughout this support by
$b^C\rho^{3-j}$ plus the small errors on the good set. Multiply by the
cutoff, choosing $P$ large before the exponents in (WD). The product
$F_*$ has the asserted bound and equals $F$ on the good set. The two
densities outside that set have negligible total mass. Normalising the
replacement costs only this same error.

*Disintegration and mixing.* Restore the common tree variables and use
the conditional kernel replacement of (WC). Keep the true base law of
$\mathcal B$ and use the extended conditional law just constructed above
it. The integrated variation cost is negligible by disintegration.
Discard exceptional $\mathcal B$ where the score matrix or the two
conditional-mean estimates in `lem-fine-angular` fail or their norm bounds
fail. Renormalise the remaining mixing measure at fixed $\mathcal D$,
discarding exceptional $\mathcal D$ if necessary. The cost is bounded by
a constant times the discarded probability. There is no cutoff depending
on the angular argument in this change of the mixing law.

For each of the retained $\mathcal B$, the potential in $(q,u)$ on the box
$$
                 |q|\le 2L^{C_1},\qquad |u|\le 2\sqrt n\,L^{C_1}
$$
is, up to an additive constant,
$$
  \langle\widehat M,\operatorname{Ad}_{h_*}\rangle
                 +\tfrac12|u|^2-\log J_{\rm Haar}(q/\sqrt n)
                 +E_{\mathcal B}(q,u).
$$
Here $\|E_{\mathcal B}\|_{C^2}\le s^{-c'}$ uniformly. To see this, substitute
the two approximated means in the square. Their differences and first two
angular derivatives cost $s^{-c}$, since the dependence is by a single
adjoint rotation. The cross term costs at most another polynomial in
$d,L$ on the box. The same estimate holds for the difference of the two
score matrices and for the derivatives. The $F_*$ term costs $b^{-J_2}$
times a fixed polynomial by composition on the chart. Choose $J_2$ large
and the power of $s$ in $d$ small as above. All constants from the
individual normalisations can be absorbed into the weights in the
mixture, independently of $q,u$. The negative logarithm of the resulting
mixture thus has the same bound on its error through order two, after
subtracting a constant: differentiate under the integral and bound the
additional score covariance by $O(s^{-2c'})$ in operator norm. In passing
to the quotient, sum over the finite centre in the same way.

*Final cutoff.* The first two terms have zero derivative at the origin
and their difference from the indicated quadratic form, after subtracting
a constant, is bounded through order two by $C n^{-1/2}L^C$ on the box.
This follows from the matrix estimate in `lem-angular-window`, Taylor
expansion of the adjoint action and the minimising choice of $\widehat h$.
The Haar term obeys the same bound. Multiply the total error after
subtracting its constant by smooth radial cutoffs on the two factors
which equal one on the half-sized box and vanish outside the displayed
box. Their derivatives through order two are bounded in operator norm
independently of the number of cells. This gives (WE).

For $C_1$ large fixed the inner box has negligible complement before this
last modification. Indeed the argument with the proxy matrix gives a
quadratic well and the other variables are conditional standard normals
up to the small translated mean and bounded tilt for each member of the
mixture. Use the exponential moment of the squared normal norm in
dimension $O(n)$ and the finite-dimensional well bound. After modification
the extended density differs from its full quadratic density by a bounded
factor globally, so the same tail estimate applies. On the inner box the
densities are proportional. Normalising therefore costs negligible variation,
proving the assertion. $\square$

<a id="lem-angular-array"></a>**Mean Hessian with the full fine record.**
There is a consequence for the joint normalised law that does not require
a factorisation of the conditional laws of different patches. Work on a
fixed compatible period. Use disjoint eligible patches of the same size $R$
as in `lem-fine-angular`, with centres separated by $cR$ in a region of
diameter at most $i^C R$ for a fixed $C$. Assume the number of centres
within distance $t R$ of any centre is at most $C'(1+t)^2$. The bank
measurements and local auxiliary seeds used in each estimator are included
among the full fine data $\mathcal F$, and the crossing paths use distinct
unheld links. The remaining fine data can be the whole prescribed fine row
record at $m$. They must be upstream of the independent chord at $i$.
Integrate out all variables except the array of common rotations
$\mathbf h=(h_{*,j})$ and condition on $\mathcal F$. Denote its normalised
negative log density by $S_\mathcal F^0$. For deterministic angles
$\xi_j$ in the comparison frames,
$$
   \mathbb E\, (S_\mathcal F^0)''[\boldsymbol\xi,\boldsymbol\xi]
                    \ \ge\ c n\sum_j|\xi_j|^2 .                    \tag{WA}
$$
The expectation is under the true joint law, including the fine data.
In particular the covariance subtracted on integrating out the other
variables cannot destroy the mean lower bound for these directions.
Here the derivatives are along simultaneous right multiplication by
$\exp(t\xi_j)$. The estimate also holds with additional angular variables
retained if their conditional density is smooth in these directions and
integrating them uses a fixed reference measure. In that case use the
conditional score identity or the same proof below.

*An unconditional covariance estimate at the required separations.* For
bounded scalar observables in two such patches, using their local forward
histories and private seeds, we use
$$
 |\operatorname{Cov}(F,G)|\le C_C(1+t)^{-4}
            \sqrt{\operatorname{Var}F\,\operatorname{Var}G}
        + O_q(i^{-q})\|F\|_\infty\|G\|_\infty ,                     \tag{WR}
$$
where $t$ is separation in units of the patch side. Here the power concerns
the marginal law before conditioning on $\mathcal F$. We give details
of the uniformity at short ratios, where a prefactor growing with the
index would matter.

First compare raw inner and outer walls at radii $r,t r$ with $t$ larger
than a sufficiently large constant and $t\le i^{\delta_0}$. Choose a
reached grid of spacing comparable to $r/(\log i)^4$, using the shorter
margins in `lem-beyond-mass`. Its index is $i+O(\log i)$ throughout this
application. On the two walls the reverse draws use disjoint private
variables and enlarged wall graphs of thickness less than $r/10$, with
negligible averaged error. Enlarge the first graph to a cube and take
a connected outer wall graph with a margin. The two graphs have disjoint
vertex sets. Take separate trees and connect them by a path with no other
incidences, applying `lem-reached-joint` on the resulting graph with
tolerance at most $i^{-5\delta_0}$. This choice is possible by taking
$\delta_0$ small after fixing the graph power relative to $i^{\delta_0}$.
The restriction to polynomial ratios and the short sampler are used only
on these local comparison boxes.

In the reference law the two vectors of standardised based logs have
linear correlation operator of norm at most $C t^{-2}$, uniformly in
their ranks. To see this, take a unit outer cycle current $w$ and put
$a=G_0w$ in mesh units. For each point within twice the inner cube,
$|\nabla a|\le C (tr)^{-2}$ with radii now in mesh units. Indeed cut the
derivative Green column off near its pole as in `lem-mean`. It pairs
unchanged with the outer current and its gradient norm is $O((tr)^{-2})$.
Subtract the constant form at the origin, which pairs to zero with every
inner cycle. Cut the difference off at twice the inner size. Its gradient
second norm is at most $C r^2(tr)^{-2}$ by the derivative estimate. Duality
gives the desired bound.

Integrate the independent tree variables and private seeds. The connector
transport randomises the frame of the second graph by Haar measure.
Simultaneous colour invariance of the reference permits averaging both
arguments over their individual root frames. Neither averaged function
has a linear Hermite coefficient, since an adjoint-invariant Lie vector
is zero for a semisimple group. In canonical coordinates each homogeneous
degree $l$ contracts by at most $(C t^{-2})^l$: this follows by applying
the one-dimensional generating function for Hermite polynomials in each
independent pair and multiplying. Summing from degree two by Cauchy-Schwarz
gives the factor $C t^{-4}$. The argument allows arbitrary bounded tables
of the two raw graphs, since restoration of the independent vertex frames
and integration of private randomness are probability kernels.

For the transfer to the original law, centre the functions at their
original means. Relative error $\epsilon\le i^{-5\delta_0}$ on the joint
law costs at most $\epsilon$ times the product of the reference second
norms by Cauchy-Schwarz, plus negligible mass times the suprema. The
reference second norms are bounded by twice the original ones with
negligible additive error by marginal comparison. The two shifted means
are handled by the same inequality on the individual marginals. This
proves the wall estimate with a constant independent of $t$ in this range.

For a larger polynomial ratio take a bounded number of consecutive wall
ratios in the preceding range, losing only fixed factors at the endpoints.
The bare plaquette law makes these raw walls an exact Markov chain.
The covariance estimate bounds the second norm of the centred conditional
expectation onto the next wall: insert that conditional expectation as the
second function, divide the quadratic inequality, and take a square root
of the negligible error, choosing the original power larger. Supremum
norms remain bounded under these kernels. Iteration costs a fixed constant
depending on $C,\delta_0$ and gives the same power of the full ratio.
Finally the histories used in a single patch can be computed in an
$O(R)$ enlargement from the microscopic links and private seeds by
`p-forward`. At bounded ratios use Cauchy-Schwarz directly. This proves
(WR), including the cases of all finer cutoffs in the range of the local
history comparison.

*The local error has variance $O(1/n)$.* For each patch take the finer
estimator $\widehat h$ of `lem-angular-window`. The matrix error bound
there gives a high probability chart. For the second moment one can
remove the logarithms: in the true common frame the antisymmetric part
of the reference cross matrix has expected squared norm at most $C N_0$.
Indeed in a canonical pair write its second vector as
$\rho x+\sqrt{1-\rho^2}\,\zeta$ with independent standard $\zeta$.
The term $x\otimes x$ drops out. The remaining skew terms are centred
and independent over the pairs, with squared coefficients summing to
$N_0$. The same upper bound up to a constant transfers to the clipped
chart statistic by relative comparison, since it is polynomially bounded
on the chart and the omitted normal tails are negligible. At the true
angle the squared norm of the derivative of the proxy potential is
therefore at most $C n$ in expectation on the good event. The finer
matrix error costs $o(1)$ there. The potential has Hessian at least
$c n$ between the true point and its minimum on the quotient, since both
are in a fixed small ball by the matrix comparison. The exceptional
event contributes negligibly by compactness. This gives
$$
          \mathbb E\,d(h_*,\widehat h Z(G))^2\le C/n .              \tag{WJ}
$$
All choices use just the local observations for this estimator.

*Integration by parts in the full conditional law.* Choose a smooth Lie
algebra function $b$ on the quotient equal to the logarithm in an identity
neighbourhood and zero outside a slightly larger chart. Put
$Z_j=b(\widehat h_j^{-1}h_{*,j})$. The variables have second moments
at most $C/n$ by (WJ). Under the right variation at the $j$th site the
derivative of $Z_j$ differs from $\xi_j$ by at most
$C d(h_{*,j},\widehat h_j Z(G))|\xi_j|$. This holds outside the identity
chart too by boundedness and separation from the identity. The other
$Z_l$ do not change, since the estimators are fixed by $\mathcal F$.
The random seed sets of the local estimators may be chosen separately.

Write $Y=\sum_j\langle Z_j-\mathbb E Z_j,\xi_j\rangle$.
By (WR) and the two-dimensional count,
$\mathbb E Y^2\le (C/n)\sum_j|\xi_j|^2$. Indeed the sum of the absolute
row bounds is controlled by $\sum_{l\ge0}2^{2l}2^{-4l}$, and the
negligible errors absorb the polynomial count. It is the *unconditional*
variance that occurs here. The centring constants in $Y$ are deterministic.
Let $\partial$ denote the simultaneous variation. Conditional Haar
integration by parts gives
$$
 \mathbb E(Y\partial S_\mathcal F^0)=\mathbb E\,\partial Y
   \ge(1-C/\sqrt n)\sum_j|\xi_j|^2,\qquad
 \mathbb E(\partial S_\mathcal F^0)^2
                        =\mathbb E\,\partial^2 S_\mathcal F^0 .
$$
The identities are on the compact group before any restriction to wells.
At the finite cutoff smoothness and positivity follow by fixing the
finer history and using a separate last chord on a link of each joining
path, then mixing. For extra retained coordinates the identities use
the fixed reference measure in those variables and variation of the
compact angle only. Cauchy-Schwarz gives (WA). In particular a constant
variation on $m_0$ blocks costs order at least $m_0 R^2/g^2$ times its
squared size in this mean estimate.

*Quantifiers.* This bound concerns the mean of the full Hessian with
the correct covariance subtraction. It does not assert that its smallest
eigenvalue is large at a sample. A direction selected after seeing all
fine data would make $Y$ nonlocal, and (WR) would no longer give the
variance estimate above.

<a id="lem-wall-moments"></a>**Moments of the full array of errors.**
The covariance bound (WR) has an $L^p$ consequence which is useful before
taking a conditional inverse. Use the same index window and centre count
as in (WA). For each fixed even $p\ge2$ and deterministic coefficients $a_j$,
$$
 \left\|\sum_j\langle a_j,Z_j-\mathbb E Z_j\rangle\right\|_p
          \le C_{p,C} n^{-1/2}\left(\sum_j|a_j|^2\right)^{1/2}.       \tag{WM}
$$
We prove this at the bare cutoff. The conditioning used in the proof
is on complete Wilson boundaries, before the fine observations are held.

*One wall in higher moments.* Let $F$ be a bounded function on an inner
raw wall and let $\Sigma$ denote an outer wall at radius ratio $t$,
$2\le t\le i^{C'}$ for fixed $C'$. Then
$$
 \|\mathbb E[F-\mathbb EF\mid\Sigma]\|_p
 \le C_{p,C'}t^{-4}\|F-\mathbb EF\|_p
          +C_{p,C',q}i^{-q}\|F\|_\infty .                         \tag{WPW}
$$
First use the two-graph comparison in (WR) up to $i^{\delta_0}$.
In the reference calculation integrate out private seeds and the
independent tree frames. The centred inner reading has only degrees
$l\ge2$ in the standardised normal coordinates. At degree $l$ the
conditional expectation in the outer coordinates contracts the second
norm by $(C t^{-2})^l$. Its $p$ norm is bounded by $(p-1)^{l/2}$ times
that second norm by the Gaussian hypercontractive inequality for a
homogeneous chaos. Thus for $t\ge C_p$ the sum is bounded by $C_p t^{-4}$
times the original second norm. For bounded $t$ enlarge $C_p$ using
conditional contraction in $L^p$. This use of the reference coordinates
bounds a conditional kernel norm only in the reference law.

To transfer it let $f=F-\mathbb EF$ and use a bounded outer function
$G$ with dual exponent $p'=p/(p-1)$. The relative error of the joint
comparison costs
$C i^{-5\delta_0}\|f\|_p\|G\|_{p'}$ plus a negligible multiple of
$\|f\|_\infty\|G\|_\infty$ by Hölder under the reference law and the
two marginal comparisons. The same bound pays for centring with the
other law. Take $G=|m|^{p-2}m$ for $m=\mathbb E[f\mid\Sigma]$
and real $f$. Then $\|G\|_{p'}=\|m\|_p^{p-1}$, so division, or taking
a $p$th root of the exceptional error, proves (WPW). For larger ratios
compose a bounded number of these estimates on successive raw walls
by the plaquette Markov property. Each conditional expectation preserves
centring and contracts the supremum norm. The conditional law of a local
interior reading given the exterior factors through the wall, so the
same estimate applies after first integrating the interior.

*One patch.* In (WJ) the same argument bounds $\|Z_j\|_p$ by
$C_p/\sqrt n$. Indeed each entry of the skew part at the common root
is a centred quadratic chaos with second norm $O(\sqrt n)$, hence
$p$ norm $O_p(\sqrt n)$, with the $p$ dependence in the constant.
Use the relative comparison on the clipped chart and the same strongly
convex well estimate as in (WJ). No probability exponent is held fixed
when increasing the moment order.

*Centred differences on disjoint interiors.* By `p-forward` localise the
readings on the union of the patches, with a fixed enlargement, before
any conditioning. The error in (WM) is negligible by the polynomial count,
the boundedness of the readings and Cauchy-Schwarz in the coefficients.
For a scalar centred reading $Y_j$ of a patch (take a unit component of
$Z_j$) let $m_{j,l}$ be its mean given the full exterior, including a raw
wall at distance $2^l R_*$ from its centre. Here $R_*$ is a fixed multiple
of $R$ enclosing the localised reading. Each $m_{j,l}$ is a function of
the wall alone. Average the private seeds in this kernel and set
$m_{j,-1}=Y_j$. By (WPW)
$$
    \|m_{j,l}\|_p\le C_p2^{-4l}/\sqrt n+O_q(i^{-q}),\qquad l\ge0 .
$$
Stop at $l_{\max}$ with $2^{l_{\max}}$ a sufficiently large fixed
power of $i$ so that $2^{-4l_{\max}}\sqrt{\#\{j\}}\le1$.
All physical radii still shrink and the index shift is $O(\log i)$.
Use the differences $m_{j,l-1}-m_{j,l}$. Colour at scale $l$ so that the
closed enlarged boxes in one colour have a spare lattice margin. Greedy
colouring needs at most $C2^{2l}$ colours by the centre count. Given the
complement of the open interiors for one colour, the differences of
that colour are independent and centred. This uses the tower property
and exact bare factorisation with those walls fixed. It would not follow
from disjointness of the finer-data records.

For a single colour, conditional symmetrisation by independent copies
and the sign moment bound, followed by Minkowski in $L^{p/2}$ after
averaging, bound the weighted sum by $C_p$ times the square root of the
sum of squared individual $p$ norms with squared weights. Sum over
colours by Cauchy-Schwarz. The loss is at most $C 2^l$, summable against
$2^{-4l}$. The last conditional means are bounded by the triangle
inequality and the choice of $l_{\max}$. This proves (WM). $\square$

<a id="lem-conditional-inverse"></a>**A conditional inverse bound for the whole array.**
Use local logarithm coordinates $Z_j$ about the estimators, in the quotient
group, and write $Z$ for the concatenated vector. On the product of identity
neighbourhoods use the negative log density relative to **Lebesgue measure**
in these coordinates, including the Haar Jacobian. Let $K_{\mathcal F}$ be
the conditional mean of its Hessian over this chart with the fine data fixed,
restricting and normalising on the chart. Take fixed small radii, with
$Z_j$ equal to the true log on a larger ball. Write $C_{\mathcal F}$ for
the conditional covariance of the smoothly extended $Z$ on the full law.
For a deterministic positive matrix $P$ on the array, including all colours,
one has, outside negligible fine data,
$$
 \begin{split}
       K_{\mathcal F}&>0,\qquad
       K_{\mathcal F}^{-1}\ \le\ C_{\mathcal F}+O_q(i^{-q})\,1,\\
 \operatorname{tr}(P C_{\mathcal F})+
 \operatorname{tr}(P K_{\mathcal F}^{-1})
       &\le C_\epsilon i^\epsilon n^{-1}\operatorname{tr}P .
                                                               \tag{WI}
 \end{split}
$$
The first line is available to each polynomial accuracy, the second for
every fixed $\epsilon>0$ simultaneously for any prescribed polynomial list
of matrices, with arbitrary inverse-power exceptional probability. Both
sides in the first line are operators, not their averages over $\mathcal F$.
The second line is a trace estimate. It does not assert an operator bound
by $C_\epsilon i^\epsilon/n$ on the entire space.

*Proof.* The probability of leaving the smaller fixed product chart is
negligible by the patch estimates and the polynomial count. By Markov this
holds conditionally at any prescribed inverse power off negligible data.
Use smooth vector fields equal to the respective coordinate derivatives on
that chart and zero outside the larger chart, on each group separately.
Let $s_a$ denote minus the divergence of the $a$th vector field with
respect to the true conditional probability. In the chart these are the
ordinary derivatives of the negative log Lebesgue density. They have
polynomial deterministic bounds through one derivative at the fixed
cutoff: fixing the finer history leaves a separate unheld chord on each
path, so moving one rotation uses one such link. Conditional integration
gives the derivative bounds for the mixture by the same derivative-ratio
calculation as in (WD). In particular the contribution outside the chart
is negligible even in matrix norm. The cutoff is needed since an exact
coordinate derivative need not be a right translation.

Write $I=\mathbb E[ss^*\mid\mathcal F]$. Conditional integration by parts
gives, with errors negligible in operator norm,
$$
 I=K_{\mathcal F}+O_q(i^{-q}),\qquad
 B=\mathbb E[(Z-\mathbb E[Z\mid\mathcal F])s^*\mid\mathcal F]
                       =1+O_q(i^{-q}).
$$
Indeed $I_{ab}$ is also the expectation of the derivative of $s_b$ by
the $a$th vector field, while $B_{ab}$ integrates the derivative of $Z_a$
by the $b$th. Positivity of the block second moment matrix gives
$BI^{-1}B^*\le C_{\mathcal F}$. The inverse exists because $B$ is
invertible. Since $Z$ is bounded per component, $\|C_{\mathcal F}\|$ is
at most polynomial, so $I^{-1}$ has the same property. The resolvent
identity with higher initial accuracy gives the first line of (WI).

For each deterministic $a$, conditional variance is at most the conditional
second moment about the unconditioned mean. Thus (WM) and Jensen imply
$$
 \|\langle a,C_{\mathcal F}a\rangle\|_{L^p(\mathcal F)}
                        \le C_p n^{-1}|a|^2 .
$$
Sum in the eigenbasis of $P$ by the triangle inequality in $L^p$ and
use Markov at a sufficiently high fixed order. This proves (WI).
$\square$

*Spatial consequence.* Take a regular two-dimensional array of spacing
comparable with $R$ and a square $B$ of side $m$ sites. Let $\nabla_B$
denote differences on its internal nearest-neighbour pairs. For any
set of polynomially many such squares, at once, (WI) gives
$$
 |\langle a,v_B\rangle|^2
 \le {C_\epsilon i^\epsilon\over n}
    \left(\|a\|_2^2+m^2\|\nabla_B a\|_2^2\right)
    \langle v,K_{\mathcal F}v\rangle .                           \tag{WIB}
$$
This holds for **every** global direction $v$ and every array $a$ on $B$,
including choices depending on the observations. In fact extend
$P=(1+m^2\nabla_B^*\nabla_B)^{-1}$ by zero, including the identity on
colours. Its trace is at most $C\log(2m)$ by the cosine basis. The
operator norm of $P^{1/2}K_{\mathcal F}^{-1}P^{1/2}$ is bounded by
its trace. Apply Cauchy-Schwarz, starting with a smaller $\epsilon$ to
absorb the logarithm. The same statement with
$\langle a,C_{\mathcal F}a\rangle$ on the left holds without the final
energy factor. In particular for the average over $B$,
$$
       |\overline v_B|^2\le {C_\epsilon i^\epsilon\over nm^2}
                             \langle v,K_{\mathcal F}v\rangle.
$$
No restriction to directions supported in $B$ occurs here. The inequality
therefore allows an arbitrary compensating change outside the square.
One cannot sum its right hand side over the squares without a localisation
argument.

<a id="lem-observed-transport"></a>**The estimates in a common observed frame.**
The frames in (WI) cannot be rotated arbitrarily using $\mathcal F$ after
taking the estimate for deterministic matrices. We now establish the estimate
separately for a family of transports through the observed side. This uses
the multiscale Wilson construction in addition to the scalar bound (WR).

Use the patches of (WA) and a spatial patch on the outer side with room
for the following paths and for the spatial reconstruction stencils. On
each scale of spacing $a_j$ the paths run in the available portion at
distance at least $C_0a_j$ from the edge. In the flat setting this is
obtained by placing their roots a fixed large multiple of $a_j$ into that
side and going in the normal direction before going tangentially. Require
the corresponding margins at the lateral boundary as well. On a region
of diameter polynomial in $i$ times $R$ one can choose matrices $O_l$ in
the adjoint group, measurable from the observed fine bank and its
reconstruction seeds, taking the errors at the individual patches to one
root. For every deterministic array $a_l$ and every fixed $p\ge2$,
$$
     \left\|\sum_l\langle a_l,O_l Z_l\rangle\right\|_p
       \le {(\log i)^{C'}\over\sqrt n}
                       \left(\sum_l|a_l|^2\right)^{1/2}.           \tag{WT}
$$
The exponent can depend on the fixed power bounding the diameter. No
subtraction of a possibly frame-dependent mean is needed.

*One group of sites.* Here is the local sum argument with logarithmic
separations. Take a level $j=i+O(\log i)$, and one site per bounded
number of mesh boxes, in a cube of side $B\le C i^{\delta_0}$ in its units,
$\delta_0$ sufficiently small. At each site $x$ use a local vector in
the frame of $V_j$ which transforms by the adjoint action at $x$. It may
use the finer history and the independent seeds in a fixed enlargement
of that mesh box at each level. Clip radially to norm $t$ with $t$ and
$t^{-1}$ bounded by fixed powers. For scalar weights $c_x$, transport
the vectors to a common root by deterministic paths of polynomial length
in this cube. Then with negligible exceptional probability their sum
has norm at most
$$
                       (\log i)^{C_2}\,t\|c\|_2 .                 \tag{WT1}
$$
All constants are uniform in the weights for the probability estimate,
not for simultaneous selection of arbitrary weights.

For the proof use the local kernels in the
[history comparison](../Archive/04-Wilson-RG/YM4_RG_Local_Sums.md#conditional-localisation-of-the-histories),
with the shorter margins proved in `lem-beyond-mass`. Colour the sites
so that within one colour the boxes of side $m=(\log i)^5$ used by the
kernels are separated by at least $(\log i)^7$. A fixed power of $\log i$
colours suffices. Given the reached field one can use private draws in
the disjoint boxes to negligible joint variation cost on the original
probability space, with the error averaged over the reached field.
Make the kernels covariant by averaging over the local site gauges and
undoing the output rotation, as in that comparison. This leaves their
error bound unchanged by Haar invariance. For a colour take trees on
the disjoint boxes and connect them by a tree in a fixed enlargement
of the cube. This can be done by connecting the contracted boxes in the
connected grid and lifting a spanning tree, using the prescribed centre
as the base of each local reading. Transporting the local reading by
the resulting root path expresses its conditional distribution using
only the based cycles of that box conjugated to the common root.
The originally prescribed path can be replaced by this one: the two
differ by a loop with a polynomial in $B,m$ plaquette filling. On
`lem-single` the error per vector is bounded by
$C (B+m)^C(\log i)^C X_j^{-1/2}t$, hence the summed error is bounded
by $t\|c\|_2$ after reducing $\delta_0$. If the common root lies in
one box, use the internal tree there. A root outside the boxes can be
chosen instead since a common left rotation preserves the norm.

Use `lem-reached-joint` on the connected tree with all local box edges
added. After whitening separately in each box the covariance of the
reference coordinates has diagonal blocks one and operator norm at most
two. Indeed the linear cycle currents are unchanged by their return
paths. As in (3) of the local sum argument the block at separation $d$
has norm at most $C(m/d)^4$, by filling both currents and using the
fourth-power curl covariance bound. This is summable by three-dimensional
packing. The joint comparison is used for the **single event** of a
large sum, with the private kernels included. No comparison of a
conditional probability at a prescribed reached value is made here.

We include the moment step. For standard normal blocks $X_x$ with
joint covariance at most $2\,{\rm Id}$ and nonnegative functions $f_x$,
$$
          \mathbb E\prod_x f_x(X_x)
               \le\prod_x(\mathbb E f_x(X_x)^2)^{1/2}.
$$
For smooth positive functions put $u_x(t)=\tfrac12\log P_t(f_x^2)$
with $P_t$ the unit-block Ornstein-Uhlenbeck semigroup. Differentiate
$\mathbb E\exp(\sum u_x(t,X_x))$. Integration by parts gives the integral
of the exponential times
$2\sum|\nabla u_x|^2-\langle\nabla u,\Sigma\nabla u\rangle\ge0$,
where $\Sigma$ is the joint covariance. Take $t\to\infty$ and use
approximation. For the moment generating function of one component
use as $f_x$ the conditional exponential moment over the private seed.
By Jensen its squared norm is bounded using twice the parameter on the
one-box law. Each one-box mean is zero by adjoint covariance and isotropy
of its cycle vector. Boundedness and the scalar exponential moment bound
for a centred variable in $[-t,t]$ now give a tail
$C\exp(-c u^2)$ at $u t\|c\|_2$, also for the vector norm in fixed
dimension. Take $u=\log i$. Restore the reached law and sum over the
colours by Cauchy-Schwarz. This proves (WT1).

*Measured paths and iteration.* At each grouping step compute the
spatial proxy $W_j$ on the observed side from $V_m$ as in
`lem-fine-angular`. Keep the auxiliary seeds as part of the fine record.
Let $h_j(x)$ denote the comparison gauge, used only in the proof.
A vector $A_x$ expressed in measured coordinates gives a covariant
vector $\operatorname{Ad}_{h_j(x)} A_x$ if its measured coordinates
are unchanged when the true gauges and initial uniform frames are
transformed together. This holds for $Z_l$ since the two endpoint
comparison gauges cancel the transformation of the true connector.
It is preserved by measured-path sums. On each path, (1) of the spatial
reconstruction and the triangle inequality allow true link transport to
be replaced by measured transport with the comparison gauges at the
ends. The accumulated error before clipping is bounded by the norm of
the vector times the sum of the link discrepancies. The latter is at
most $i^{-c}$ outside negligible mass by the arbitrary moment orders,
the strength bound and the small choice of $\delta_0$. The power is
chosen to pay for $\|c\|_1/\|c\|_2\le C B^{3/2}$. Conjugation at the
common root does not affect (WT1).

For precision in specifying the frames, start at a grid of spacing
comparable to $R$. Each initial patch can be attached to a site a bounded
number of these spacings away, inside the available side. Use the measured
outer-bank paths on its original mesh and the measured changes of basis
in the spatial blocking to take its vector to that site. Use one compatible
list of spatial jumps starting with the reconstruction used for $Z_l$,
and continue the list to coarser grids. The shorter initial jump occurs
at the fine end. One may round the initial grouping spacing upwards by
one jump if needed, but then the group at that scale must count the
sites at their original spacing. Equivalently take a final shorter move
to spacing comparable with $R$ for the initial attachments and compute
the subsequent proxies on their own compatible lists with the same
initial site frames. Between two separately constructed measured bases
use the product of the measured changes through a common fine vertex.
These changes only have to be orthogonal, local and invariant under
the simultaneous transformation above. No assertion equating two
unobserved comparison gauges is needed: at the next step (WT1) applies
to the resulting local vector after multiplication by the new comparison
gauge. All operations in the attachment use a fixed multiple of $R$ in
physical distance. The frame at a block centre can equivalently be
carried via the retained centre of its spatial block and the measured
minimising matrix there.

Group the resulting sites in cubes of side of order $i^{\delta_0}$,
using an available reached spacing for the next grid and paths of
length $O(i^{\delta_0})$ on the current one. Use bounded rounding and
a shorter final step. A group sum, taken to its new root, is local in
the finer history in a bounded neighbourhood in the new mesh units
since the physical ranges form a geometric series. Independent seeds
used by several nearby groups can be kept in their local supports, as
the colour separation is applied before using private kernels. There
are boundedly many grouping stages for the prescribed polynomial
diameter. Their paths and changes of basis are independent of the
weights.

For a deterministic scalar list at the leaves divide each group sum
by the second norm of the weights below it, ignoring zero groups. At
the next step use those second norms as weights. Initially the bound
$C(\log i)^C/\sqrt n$ holds off negligible mass by `lem-angular-window`.
Clip at that bound, and at the bound resulting from (WT1) at each
subsequent level. These clips change the sum only on negligible events,
since there are polynomially many groups. The loss is a fixed power of
$\log i$ in total. On the exceptional events the original sum is
polynomially bounded times the second norm of the weights. This proves
the moment assertion for scalar weights and vector sums. Use one such
sum per output component to obtain (WT) for the indicated arrays.
The matrices $O_l$ are the products of the measured transports and
changes of basis just specified.

*Conditional consequence.* Write $\mathcal O=\operatorname{diag}(O_l)$.
For every fixed deterministic list of weights the proof of (WT) in fact
gives the same upper bound with a fixed logarithmic power off negligible
mass. Apply this to the eigenvectors of the square matrices in (WIB).
There are polynomially many of them even if all lattice squares are used.
Condition on $\mathcal F$ after taking this union. The total conditional
mass of the exception is still negligible off negligible fine data,
by Markov with the probability power chosen larger first, and the
unclipped norms are bounded by a polynomial. Consequently for a common
constant $C_3$, with the array in the observed frame, simultaneously
on the squares,
$$
 \operatorname{tr} P_B\mathcal O C_{\mathcal F}\mathcal O^*
 +\operatorname{tr} P_B\mathcal O K_{\mathcal F}^{-1}\mathcal O^*
       \le {(\log i)^{C_3}\over n},\qquad
 P_B=(1+m^2\nabla_B^*\nabla_B)^{-1}.                              \tag{WTC}
$$
Here $m$ is the side count of $B$ and $P_B$ is extended by zero. Indeed
the conditional second moments in those directions have the required
bound by (WT), the trace of $P_B$ is logarithmic and the first line of
(WI) is an operator inequality in the original coordinates. This order
of operations is essential for the random matrices $\mathcal O$.

<a id="lem-angular-response"></a>**Response on a large square.** For a scalar
observable $Y$ of the full history put
$$
 v_l(Y)=\mathbb E\left[
        (Z_l-\mathbb E[Z_l\mid\mathcal F])Y\mid\mathcal F\right].
$$
Allow $\mathbb E[|Y|^2\mid\mathcal F]\le1$ and take the bounds below for
real components. These are conditional responses in the Wilson law. For
example $v$ is the derivative at zero of the conditional means under the
normalised tilt by $1+\lambda Y$ for bounded $Y$. On the same good data,
for every such $Y$ at once and every $B$ of physical side $S=mR$,
$$
 \sup_{m^{-2}\sum_B|f_l|^2+\sum_B|\nabla_B f|^2\le1}
 \left|m^{-2}\sum_{l\in B}\langle f_l,O_l v_l(Y)\rangle\right|
       \le (\log i)^{C_4}\,{g\over S}.                             \tag{WRP}
$$
Indeed $v v^*\le C_{\mathcal F}$ by conditional Cauchy-Schwarz, so
$\|P_B^{1/2}\mathcal O v\|^2$ is bounded by (WTC). Apply duality and
$m\sqrt n\asymp S/g$. The same conclusion holds for any direction
$v$ with $\langle v,K_{\mathcal F}v\rangle\le1$, using the other
term of (WTC). The coefficients $f_l$ and $Y$ can be chosen after
seeing the data. One can include extra conditioning in $\mathcal F$
for the response estimate, since the second moment argument uses only
measurability of the transports. For the Hessian assertion the extra
conditioning must still permit angular integration by parts.

In particular, after multiplying by
$\sqrt{X_i\log(2+S/g)}$, the right hand side goes to zero when
$S\ge i^\epsilon\sqrt{X_i}g$ for any fixed $\epsilon>0$, within the
polynomial region. Thus a rescaled response in these measured
coordinates cannot have a nonzero distributional limit on such squares.
This uses neither a pointwise lower bound on the random angular Hessian
nor a replacement of a conditional covariance by the inverse of the mean
Hessian. Both terms of (WTC) have been estimated separately.

*Angular probes.* The same proof prior to taking conditional means gives
the following specific application to an observation. Let $f$ have the
normalisation in (WRP), even if selected from the fine data. Define
$$
 D_f={\sqrt{X_i\log(2+S/g)}\over m^2}
                   \sum_{l\in B}\langle f_l,O_l Z_l\rangle .
$$
The simultaneous bounds on the scalar projections of $\mathcal O Z$
give $|D_f|\le (\log i)^{C_5}\sqrt{X_i}\,g/S$ off negligible mass.
They bound the actual error about the observed estimate, not only its
conditional variance. Hence for $S\ge i^\epsilon\sqrt{X_i}g$, recording
this scalar plus an independent normal error of standard deviation
$i^{-\epsilon/2}$ costs at most relative $O(i^{-\epsilon/3})$ plus
negligible variation versus recording the noise alone. Indeed at fixed
history the log ratio of the two kernel densities, under either draw,
is bounded by $i^{\epsilon/2}|D_f||N|+i^\epsilon D_f^2/2$ for a standard
normal $N$. Use $|N|\le\log i$, then integrate. Any other records of
the history can be retained in this comparison.

There is a restriction in applying this result to `lem-cap-transfer`.
There $j$ was obtained from a primitive of an energy-bounded free
potential, in one specified gauge, and the cutoff pairing uses its
squared second norm. Here the estimates concern smooth averages of
the errors of actual joining paths in a hierarchy of observed frames.
For an identification with that pairing one must compare the two
coordinates, and either establish compactness of the corresponding
responses or avoid the squared norm. A small negative Sobolev norm
of arbitrary arrays by itself does not give that compactness.

<a id="lem-nested-frames"></a>**Comparing the measured transports with a common
gauge.** The following choice in (WT) controls the error even at the
normalisation $\sqrt{X_i\log(2+S/g)}$. The gauges in the proof are used
to compare random variables. This is not a change of integration variables
and requires no assertion about a gauge-fixing determinant.

*The true grids.* Work on the nested straight grids of the Wilson history
on a patch of diameter at most a fixed power of $i$ times $a_i$.
Start with a grid on which the enlarged patch has bounded diameter
in mesh units, then descend to the required grids. In this paragraph
the inclusion of coarse sites among fine sites is used. Put
$\epsilon_i=(1+\log i)^C/\sqrt{X_i}$. On these $O(\log i)$ levels
the strength ratios are bounded by the one-step increments and
`p-strength`. Outside negligible probability all plaquettes have
distance $O(\epsilon_i)$ from one, and each coarser link differs from
the straight fine segment between its endpoints by $O(\epsilon_i)$.
For the latter assertion compare each path with the central one by its
bounded plaquette filling at one step, then use the ordinary mean, drift
and chord bounds on the regular branch as in the
[spatial proxy calculation](../Archive/06-Spatial-reconstruction/YM4_Spatial_Proxy.md).
The drift estimate uses the sum of its exponentially decaying rows over
successive neighbourhoods, with the remote tail cut at a logarithmic
power. Use `lem-single` and the chord tail on the polynomial enlargement
before summing over levels. Allow a geometric sum of margins to pass
between adjacent grids.

One may impose a **single** choice of frames on the nested sites so
that all transformed links are $O(\epsilon_i)$ from one simultaneously.
At the coarsest grid use a tree and bounded fillings. Here is the
refinement step, with fixed spacing ratio $L>1$. Suppose the current
coarse bound is $d_0$. For each fine site take the multilinear weights
of the corners of its enclosing coarse cube. Transport their assigned
frames to that site along fixed coordinate paths and project the weighted
matrix average back to the group in the faithful representation. At a
shared face only its corners have nonzero weights, with the same paths
from both cubes. At an old site its frame is unchanged.

To estimate a fine edge use a local tree frame on a bounded number of
neighbouring cubes so the fine links there are $O_L(\epsilon_i)$ by
bounded fillings. Adjacent coarse frames in this local gauge then
differ by at most $d_0+O_L(\epsilon_i)$ in chord norm. Ignoring
$O_L(\epsilon_i)$ changes, the two averages for the fine edge differ
by $1/L$ times a convex combination of these neighbouring differences.
All corner frames are in a ball of radius $O_L(d_0+\epsilon_i)$ about
one of them. Nearest-point projection has Lipschitz constant at most
$1+O_L(d_0+\epsilon_i)$ there, by the orthogonal differential at the
group. Thus the new bound is
$$
       d_1\le (1+O_L(d_0+\epsilon_i))d_0/L+C_L\epsilon_i .
$$
The construction is intrinsic under site changes since the common
multiplication at the refined vertex is isometric and commutes with
nearest-point projection. Iteration proves the claim without a loss
exponential in the number of grids. Denote these site changes by $G_x$.

*Measured changes of scale.* Write $\sqrt n\asymp R/g=i^\rho$ up to
fixed constants, with $\rho>0$ fixed as in `lem-fine-angular`. Choose
the small jump exponent $\delta_1$ there still smaller if needed.
Use the same nested spatial reconstruction from $m$ down to $i$ and
continue with jumps of ratio $B\asymp i^{\delta_1}$ to the top of the
region. The spacings used for $g/a_i$ and $R/g$ may be rounded to
products of these jumps by choosing their power exponents to be fixed
integer multiples of $\delta_1$ and using a common rounded jump ratio.
Equivalently take a fixed number of comparable jumps with bounded
rounding factors. The number of jumps from $i$ to the top is bounded
independently of $i$. All intermediate computed proxies obey the same
moment estimate by the induction of the spatial proxy. Use this choice
of axes and jumps in (WT), taking $\delta_0$ there equal to the small
jump exponent.

In the common gauge write $H_j(x)=G_x h_j(x)$ for the change from each
measured frame to the common one. At all the sites used below, except
with negligible probability, every measured link in these frames is
within
$$
           \Delta=C i^{\delta_1/10+\eta}\epsilon_i
$$
of one by the arbitrary moment estimate with fixed $\eta>0$. Hence
transport along a path of $O(B)$ measured links agrees with the
change of endpoint frames up to $O(B\Delta)$. In the spatial blocking
step write $g_x$ for the minimising matrices and $y$ for the new centre.
The competitor $H_j$ has squared cost at most $C B^3\Delta^2$ in the
block. Each transformed internal link at the minimum therefore has
distance at most $C B^{3/2}\Delta$ from one. Moving along a path inside
the block gives
$$
  \sup_x d(H_j(x)g_x^{-1},H_j(y)g_y^{-1})\le C B^{5/2}\Delta .
$$
The nested true paths used in the comparison gauge at the next level
are also within $O(B\epsilon_i)$ of one in the common gauge. Consequently
$H_{\rm next}(y)$ differs from $H_j(y)g_y^{-1}$ by at most
$C B^{5/2}\Delta$, by the projection formula for the new comparison frame.

To attach the initial measured patch frame at level $i$ to the grid of
spacing comparable with $R$, use the same construction at every
intermediate jump. Move first to a new centre farther into the observed
portion by $O(B)$ current links, then use the measured $g_y$ there.
This keeps the stencils inside that portion. Only the initial attachments
are made before grouping the sites, and their entire support is $O(R)$.
Afterwards use one such move per grouping level. Products of these
orthogonal maps give a choice of $O_l$ in (WT) satisfying
$$
       \sup_l\|O_l-\operatorname{Ad}_{H_{\rm top}^{-1}H_i(x_l)}\|
                       \le C i^{\rho/2}/\sqrt{X_i},                \tag{WTG}
$$
where $x_l$ is the outer root of patch $l$ and $H_{\rm top}$ is common.
Indeed choose $(5/2+1/10)\delta_1+\eta<\rho/2$ with slack. No long
transport in a single fine grid occurs.

*Size at the jump normalisation.* The bounds for actual samples preceding
(WRP) hold simultaneously with $\max_l|Z_l|\le(\log i)^C/\sqrt n$.
For any of the functions $f$ there, the error in the average from replacing
the measured transports by the common-gauge ones in (WTG), multiplied by
$\sqrt{X_i\log(2+S/g)}$, is at most
$C(\log i)^C i^{-\rho/2}$. The same bound holds after conditional
pairing with any $Y$ of conditional second norm at most one, by
Cauchy-Schwarz, the polynomial bounds and disintegration of the negligible
exception. The common top rotation must be kept inside a conditional
expectation if it is random; for sample bounds its choice is immaterial.
This argument transfers the small smooth averages of the **rotation
errors**. It does not estimate an absolute open path in an arbitrary gauge.

<a id="lem-retained-join"></a>**Joining paths in the retained field.**
For (WT) through (WRP) there is a useful replacement of the rotation
itself. Let $a_k$ be comparable to the physical gap $g$, up to fixed
rounding, and use the nested sites of the straight history. At time
zero choose two roots on the $k$ grid, a bounded number of $k$ steps
into their respective banks, at matching locations along the opening.
They are also sites of all the finer grids. A straight joining path
$P_l^k$ of bounded length, in patch $l$, belongs to $D_k$ in
`lem-beyond-mass` since every point is within $C g$ of the observed
part. Use the same roots in the $i$ chart; leave enough room for the
proxy and allow $O(g)$ measured paths inside the banks to the ends of
the connector. Take distinct joining links for disjoint patches.

In the comparison at the roots replace the unobserved $h_i(x)$ of the
spatial reconstruction by $\widetilde U(x)$, obtained by starting from
the inverse initial uniform frame at the same vertex at $m$ and multiplying
by the inverse measured changes $g_x^{-1}$ at the retained centre at
each jump to $i$. It is a function of the observed links and seeds.
The same centre occurs at every step. By the change-of-scale estimate in
`lem-nested-frames` from $m$ to $i$,
$$
            d(\widetilde U(x),h_i(x))\le C i^{\rho/2}/\sqrt{X_i}
$$
off negligible probability. Use a shorter first jump if necessary. The
number of jumps remains bounded since $m-i=O(\log i)$ with a fixed
constant. Put
$$
 H_l^k=\widetilde U(x_{-,l})^{-1} P_l^k\widetilde U(x_{+,l}),
       \qquad Z_l^k=b(\widehat h_l^{-1}H_l^k),
$$
with group elements projected to the quotient where needed. Here $b$
is the smooth log of (WA), and the estimator is still the one constructed
at level $i$. These variables are functions of the retained links and
the fixed observed seeds.

In the common gauge, both the old joining path at $i$ and the new one at
$k$ are within $C s\epsilon_i$ of one, where $s=g/a_i$. Hence the change
in rotation is bounded by $C(s\epsilon_i+i^{\rho/2}/\sqrt{X_i})$.
This is $o(1/\sqrt n)$ by the small chart powers and `p-strength`.
In particular $\max_l|Z_l^k|\le(\log i)^C/\sqrt n$ outside negligible
probability. This comparison is used **only** to obtain the size of one
reading. Multiplying this error by the size of the array would fail.

Instead repeat (WT1) for the new local inputs. They use the history at
$k$ and finer, still strictly on the fine side of the first grouping
level of spacing comparable with $R$. Under a simultaneous change of
the underlying frames and of the initial seeds, $\widetilde U$ transforms
at its own site, so $H_l^k$ has invariant measured coordinates. The
locality and covariance hypotheses in (WT1) still apply. Thus (WT),
(WTC) and (WRP) hold for these new variables. In (WI) the conditional
mean Hessian is now that for the new coordinates, using the last
chord on a separate link at level $k$ given its finer history. This
does not transfer the pointwise Hessian calculation (WF) by continuity
of the paths; the inverse estimate instead follows directly by conditional
integration by parts. In fact with the chosen frames $\widetilde U$
fixed by the fine data, the log estimate at a sampled point only enters
through (WT), with no differentiation of a difference of transports.

<a id="lem-relative-primitive"></a>**Matching two histories on the observed
portions.** The next consequence is for the angular response of the
original Wilson law. Use a square of the array of side $S=m_B R$ in
physical units, $S\ge i^\epsilon\sqrt{X_i}g$, inside the polynomial
window. Require both banks with the stencil margins of
`lem-observed-transport`, choosing the corresponding paths on both.
The following estimates are uniform for polynomially many such choices.
Use group elements in the adjoint quotient, where the log below is
unambiguous near one. Write $O_{\pm,l}$ for the observed group
transports, directed so that they take the respective measured frames
to their top roots by the adjoint action. Define
$$
 W_l=O_{-,l}\widehat h_l O_{+,l}^{-1},\quad
 Y_l=O_{-,l} H_l^k O_{+,l}^{-1},\quad
 e_l=\log(W_l^{-1}Y_l)=\operatorname{Ad}_{O_{+,l}}Z_l^k .
$$
Only $Y_l,e_l$ here use unobserved fields. The error bounds apply to
these formulas off negligible mass.

Let $G_x$ be the common gauge of `lem-nested-frames`. Put
$T_{\pm,l}=G_{x_{\pm,l}}\widetilde U(x_{\pm,l})O_{\pm,l}^{-1}$.
On the two sides these matrices are within
$\alpha_i=C i^{\rho/2}/\sqrt{X_i}$ of respective single matrices
$T_\pm$, by (WTG) and the centre estimate. Thus
$$
       Y_l=T_{-,l}^{-1} P_l^{k,G} T_{+,l},\qquad
       d(Y_l,C_*)\le C\alpha_i,\qquad C_*=T_-^{-1}T_+ ,
$$
where $P_l^{k,G}$ denotes the joining path in the common gauge. The
error $e_l$ is only known individually to size $(\log i)^C i^{-\rho}$.
Its observed-frame mean, however, is bounded by
$(\log i)^C g/S$ by the sample version of (WRP). Therefore the **observed**
Riemannian mean $C_B$ of the $W_l$ satisfies
$$
                        d(C_B,C_*)\le C\alpha_i .
$$
Indeed all $W_l$ lie in a shrinking ball about $C_*$. The gradient there
of the mean squared distance, up to a constant factor, is the mean of
$\log(C_*^{-1}W_l)$. Write $C_*^{-1}W_l=(C_*^{-1}Y_l)\exp(-e_l)$.
The log differs from $\log(C_*^{-1}Y_l)-e_l$ by at most
$C\alpha_i |e_l|$, by the local product formula, with no error involving
$|e_l|^2$ alone. The Hessian of half the squared distance is uniformly
positive in that ball, by smoothness near the diagonal. Choose the
unique local mean there, or equivalently the global minimiser for
sufficiently small diameter, with a measurable choice on failure.

Apply a common left rotation $T_+^{-1}$ to the gauge $G$ in this sample,
writing $G$ henceforth for the result. At the two ends define
$$
 L_{-,l}=\log(G_{x_{-,l}}\widetilde U(x_{-,l})O_{-,l}^{-1} C_B),
 \qquad
 L_{+,l}=\log(G_{x_{+,l}}\widetilde U(x_{+,l})O_{+,l}^{-1}).
$$
Both are $O(\alpha_i)$. The other factors multiplying $G$ on the right
are fixed by the observed data. By the exact product formula,
$$
 e_l=\log P_l^{k,G}-L_{-,l}+L_{+,l}
          -\log(C_B^{-1}W_l)+\mathrm{err}_l,\qquad
 |\mathrm{err}_l|\le C\left(\alpha_i^2+
                \alpha_i(\log i)^C i^{-\rho}\right).             \tag{JP}
$$
For the second product use $W_l^{-1}Y_l=(C_B^{-1}W_l)^{-1}C_B^{-1}Y_l$
with the second factor within $O(\alpha_i)$ of one. This is why the
quadratic error from simply linearising all measured links is avoided.
Even after multiplication by $\sqrt{X_i\log(2+S/g)}$ the stated
remainder tends uniformly to zero by $\rho<1/8$ and `p-strength`.

Now draw two independent histories conditionally on the same fine
observations and seeds, using this gauge choice in each. Let
$\Lambda_{\pm,l}=\log(G^{(2)}_{x_{\pm,l}}(G^{(1)}_{x_{\pm,l}})^{-1})$,
and let $\Delta A_l$ be the sum of the differences of the logs on the
oriented links of the short joining path in the respective gauges.
Then the full measured term in (JP) cancels. The difference of the
$L_{\pm,l}$ is $\Lambda_{\pm,l}+O(\alpha_i^2)$, and the replacement
of a path log by the sum costs $O(\epsilon_i^2)$ since the path has
bounded length. Hence outside negligible probability
$$
 \sup_{m_B^{-2}\sum |f_l|^2+\sum|\nabla_B f|^2\le1}
 \left|{\sqrt{X_i\log(2+S/g)}\over m_B^2}
   \sum_{l\in B}\langle f_l,\Delta A_l-
                       (\Lambda_{-,l}-\Lambda_{+,l})\rangle\right|=o(1).
                                                                  \tag{JP2}
$$
The sign convention uses link transformation $U_{xy}\mapsto G_x U_{xy}
G_y^{-1}$ and the path directed from minus to plus. These endpoint values
are values of a relative site gauge: on the common held links at mesh $m$
the two transformed fields are related exactly by
$G^{(2)}(G^{(1)})^{-1}$. The site gauges at the path endpoints make sense
on that grid because the sites are nested. This assertion assumes lifts
agree on the common held links; for the adjoint fields equality of the
quotient links suffices.

The estimate is on the actual two-copy law. Each copy has the original
marginal, so only a union bound is needed in returning from the good
sets. The estimates also hold in each fixed moment for the displayed
supremum with bounded log conventions on failure, since the loss there
is polynomial. Thus they hold for a pairing against any history observable
of bounded conditional second norm, off negligible fine data with an
arbitrarily small power loss. In particular a nonzero smooth limiting
jump of these opening transports at this normalisation is excluded.
The estimate is in the dual of the scaled first Sobolev norm. It neither
bounds the full energy of a difference of independent samples nor
changes the expectation defining $K_{\mathcal F}$ into a pointwise
Hessian.

<a id="lem-crossing-lift"></a>**Comparing a retained path with the fine angular average.**
For the flat quadratic reference this comparison can be made on the entire
array at once. At each tangential site $p$ of the $k$ grid use a parallel
normal path of a fixed number of steps, with endpoints inside the banks by
at least $C a_k$. Write $T_p$ for its linear transport. Denote the fine
crossing transport averaged on its projected tangential cell by $\theta_p$,
with the fine spatial bank links held at zero. Then
$$
 \sum_p |T_p-\theta_p|^2+
           \sum_{p\sim p'}|\theta_p-\theta_{p'}|^2
                  \le C(1+m-k)^C\,\mathcal Q_{\rm chain}.          \tag{CL}
$$
Here $\mathcal Q_{\rm chain}$ uses unscaled link variations $A_j$,
with the common strength factored out. Use the straight flat chain
with real added noises $\eta_j$ and the ordinary steps of the construction:
$$
 \mathcal Q_{\rm chain}\asymp
                 \|d A_m\|_2^2+\sum_{j=k}^{m-1}\|\eta_j\|_2^2 ,
 \qquad A_{j-1}=M_j A_j+\eta_{j-1}.
$$
Extra nonnegative steps may be included. Equivalently take the minimum
over omitted variables at fixed retained coordinates. All tracks must
be on the full grid before taking this minimum. The centre and endpoint
terms of the linear maps are important here because the paths are open.
The claim does not replace a nonlinear conditional density by this reference.

*Step bounds.* Before the final drift the unscaled linear map averages the
translated $L$-step lines with their endpoint connectors. Curl cancels
the connectors and sums the $L^2$ plaquettes on each translated face.
The absolute row and column sums of this curl map are $L^2,L^{-2}$,
respectively, so its second norm is at most one by
[IV, the flat projection estimate](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1953).
The derivative of the chord centre in the
[normalised flow](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1966)
is $(1-s_0 Q)^{1/2}$ on the output, where $Q$ is the stationary
output Hessian. Indeed the linear equations are
$(1-tQ)Z_t=Y_t$, $\dot Y_t=-Q Z_t/2$. The convolution $Q$ is
nonnegative and annihilates gradients; the curl square in each Fourier
fibre is scalar on their orthogonal complement. Thus the centre derivative
contracts the curl norm. Its difference from the identity as a map to
links is bounded by $C$ times the incoming curl norm by
$Q\le C d^*d$ and the spectral theorem. A fixed number of elementary
steps per retained jump costs a fixed factor in the following difference
estimate. With $P_j$ reading the straight fine segment at each coarse
edge,
$$
 \|d A_{j-1}\|_2\le\|d A_j\|_2+C\|\eta_{j-1}\|_2,\qquad
 \|A_{j-1}-P_j A_j\|_2\le C(\|d A_j\|_2+\|\eta_{j-1}\|_2).
$$
For the latter, each translated line including its connectors differs
from the straight segment by a curl on a fixed filling with bounded
overlap. In particular $\max_j\|d A_j\|_2\le C\sqrt{1+m-k}
\,\mathcal Q_{\rm chain}^{1/2}$.

*Transport of an array of currents.* Start with arbitrary coefficients
$c_p$ and take the sum of the corresponding paths. At a refinement
replace each normal line segment by its $L^2$ parallel translations in
the two tangential directions of the row, with equal weights, joining
to its old endpoints inside the bank when the full line is considered.
The path identity for each segment includes both short tangential returns.
The returns at intermediate vertices cancel exactly for a common shift,
so no length factor enters. A single change costs a pairing with
$A_{j-1}-P_j A_j$ and a sum of pairings with elementary curls by fixed
rectangular fillings. Their overlap per fine plaquette is bounded since
the step ratio is fixed.

More explicitly after $l$ refinements let $J_l$ be the array of normal
segments, with the tangential endpoints on the original two bank planes.
Each normal edge splits into $L^3$ edges of coefficient divided by $L^2$,
with disjoint tangential columns for distinct translated lines. Thus
$\|J_l\|_2=L^{-l/2}\|J_0\|_2$ and $\|J_0\|_2\le C\|c\|_2$.
Keep the return currents on the two planes as a separate array $B_l$.
At each refinement of a return edge use the $L^2$ translations in the
row perpendicular to that edge, again with both short connectors, using
the following common-shift convention to ensure cancellation at turns.
Average over all $L^3$ shifts in the spatial row, the same for every
edge, joining each shifted vertex by the same coordinate path for every
incident edge. For a fixed orientation the normalised sum of shifted
segments has absolute column sum $L$ and row sum $L^{-2}$, so the
operator norm is at most $L^{-1/2}$. The connector contribution is a
bounded operator on the divergence of the incoming current; this
divergence consists of the original endpoints minus the current normal
line endpoints and has norm at most $C\|c\|_2$. The new normal-line
returns also cost at most $C\|c\|_2$ in second norm. Thus
$$
               \|B_{l+1}\|_2\le L^{-1/2}\|B_l\|_2+C\|c\|_2 .
$$
This is the reason to diffuse the old returns instead of simply
subdividing them. Their total spatial range away from the endpoint
planes is bounded by $C a_k$ by geometric summation. Leave this much
room inside the observed portions. In particular all returns at the
final level pair to zero with the held fine links. The tangential
translations of the normal lines tile the projected fine cell, so the
remaining pairing is exactly $\sum c_p\theta_p$. The total error by
the step bounds is at most $C(1+m-k)^{3/2}\|c\|_2
\mathcal Q_{\rm chain}^{1/2}$. Dualise to obtain the first term of
(CL). The argument uses nested cell representatives or a fixed
translation of the tangential cell convention.

For neighbouring cells subtract the two $k$-level paths and complete
them by the two tangential links on the bank planes. The closed rectangle
is a sum of a bounded number of coarse plaquettes, with bounded overlap.
For any combination of the two tangential link arrays apply the return
refinement alone; its divergence is bounded in second norm by a constant
times the starting norm and remains at the original vertices. The final
pairing is again zero. Hence the neighbour differences of $T_p$ obey
the same estimate. This and the first term prove (CL). $\square$

<a id="lem-measured-penalty"></a>**Charging a whole partition of angular observations.**
There is a local estimate on all the modes of the flat crossing form
which does not sum an entire energy bound anew for each square.
It uses the true array estimate to pay for an auxiliary change of
measure. The size of the term it supplies and the remaining nonlinear
problem are given explicitly below.

Take a flat square of physical side $D$ tiled by patches with one
joining path per square of side $R$, on a regular subgrid of the
$k$-grid, $a_k\asymp g$. Use interior margins as in `lem-retained-join`.
Use $n_*=(R/a_k)^2\asymp n$, taking nested integer multiples, and
partition the array into $N=(D/L)^2$ disjoint squares $B$ of side $L$.
Write $m_B=L/R$. Choose $\tau>0$ and put
$$
     \mu=i^{-\tau}/N,\qquad
     P(Z)=\tfrac12\mu n_*\sum_B m_B^2
                     \left|\overline{\mathcal O Z^k}_B\right|^2 .
                                                               \tag{PA}
$$
First, with $v$ in the same log coordinates, $2P(v)$ is bounded by
$\langle v,K_{\mathcal F}v\rangle$ on good fine data. This follows
by applying (WTC) separately on each square, using $i^{-\tau}$
to absorb the logarithms. No independence between blocks enters.
Second, the *sample* estimate of (WT) gives
$0\le P(Z)\le i^{-\tau}(\log i)^C$ off negligible mass. Therefore
tilting the full Wilson law by $\exp(-P)$ and normalising gives
two-sided relative comparisons at tolerance $O(i^{-\tau}(\log i)^C)$,
up to negligible mass. Indeed the tilt is at most one, and its mean
is bounded below by $1-O(i^{-\tau}(\log i)^C)$. The same applies at
fixed fine data outside negligible data by disintegration of the bad
event. This changes the negative log conditional density of the actual
path coordinates by precisely (PA) plus a constant. The observation
rotations are fixed at this conditioning.

For any conditional product comparison the same tolerance, up to
a constant, suffices to transfer back. Clip the density ratio and
normalise, disintegrate the clipped law and restore the two laws at
negligible variation cost. Equivalently, to avoid multiplying an
unbounded conditional density, use inequalities of measures on both
sides of the comparison. In particular $\tau$ can be chosen strictly
larger than the power required in the one-ring relative tolerance.
This argument uses the estimates for an entire partition, not a sum
of exceptional probabilities for independently postulated noises.

*The quadratic form in a common frame.* First consider the linear
reference with the variation of each joining coordinate given by
the path sum $T_{p_l}$ from (CL) in a common frame, where $p_l$
is the selected site in its $R$ square. One has for every variation
$$
 \begin{split}
 X_i\mathcal Q_{\rm chain}
 +\mu n_*\sum_B m_B^2|\overline{T_{p_l}}_B|^2
      &=(1+O(i^{-c}))\left(
 X_i\mathcal Q_{\rm chain}+\mu\sum_p|\theta_p|^2\right)
                                                               \tag{PB}
 \end{split}
$$
as a two-sided form estimate with the powers chosen below. The sum
over $p$ is the entire $k$ grid on this square, not just the sampled
sites.

Here is the approximation error. Let $B$ have side $M_B=L/a_k$ in
grid units, and let $U$ be the array obtained by spreading the average
of the selected $T_{p_l}$ on $B$ over all $M_B^2$ sites of $B$.
Then
$$
 \sum_p|U_p-\theta_p|^2
   \le C(\log i)^C (M_B^2+n_*\log(2n_*))\mathcal Q_{\rm chain}.  \tag{PC}
$$
Indeed the deviation from the true average on $B$ costs $C M_B^2$
times the internal square gradient sum by Poincaré. For a square of
side $D_*=R/a_k$ the deviation at a single chosen site from its mean
squared is at most $C\log(2D_*)$ times the internal square gradient
sum. This follows by the diagonal inverse Laplacian estimate from
the cosine expansion in `lem-fine-angular`. Jensen for the averages
over these small squares then costs $n_*\log(2D_*)$ times the global
gradient sum. Finally replacing the selected $\theta_{p_l}$ by
$T_{p_l}$ costs at most $n_*$ times the first sum in (CL).
This proves (PC), with no factor $N$ on its right.

The same estimate for (PB) holds if each $T_{p_l}$ is first acted on
by a matrix $B_l$ within $O(i^{-c_1})$ of a common orthogonal
matrix. Indeed
$n_*\sum_l|T_{p_l}|^2\le C\sum_p|\theta_p|^2+
 C(\log i)^C n_*\log(2n_*)\mathcal Q_{\rm chain}$
by the same small-square estimate. The squared error times $\mu$
is thus small compared with the right side of (PB). Use the triangle
inequality on the square roots of the forms. This permits changes
from the measured log differential to a common frame: at a fixed
sample the derivative of the log in right translated coordinates is
$1+O(|Z_l^k|)$; (WTG) and the retained-centre estimate align the
endpoint frames. In this statement the input is the right translated
velocity of the **whole** path, in the common frame. If one starts
instead with link velocities there is a separate transport correction
described below.

*Powers.* Let $A=i^{\tau/2}\sqrt{X_i}\,a_k$ and take
$$
         L\asymp\sqrt{AD}\,i^{-\zeta},\qquad
         e_*=\sqrt{X_i/\mu}\,a_k=AD/L
               \asymp\sqrt{AD}\,i^\zeta ,
$$
with $\zeta>0$ fixed and nested rounding. In particular
$\mu M_B^2/X_i=(L/e_*)^2=O(i^{-4\zeta})$,
and $n_*\log(2n_*)\ll M_B^2$ when $L/R$ grows by a power.
These inequalities and (PC) prove (PB).
For $D\asymp i^a r$, $r\ge i^{C_0}g$, one may take
$C_0>a+\tau/2+1/2+2\zeta+2$ with strict slack, since $X_i\le C i$.
Then $L/R$ grows by a power and $i e_*\ll r$. The term on the right
of (PB) is precisely the averaged angular term in `lem-slit` with
$e_B=e_*$, after division by the strength and with tangential squares
of side $a_k$. Its strength is allowed to decrease with the size of
the region. The covered area and the region for which $D$ is used
must be the same in selecting the powers.


*Second derivative of the added term in link coordinates.* Work at a
sample in the common gauge of `lem-nested-frames`, freezing that
choice during differentiation. Use the right translated exponential
paths on links with velocities $A_j$ and keep the fine observations
fixed. In the flat chain one can choose the representative by setting
the velocities on all but one link of the unheld interval of each
selected normal path to zero. Indeed add a gradient on the interior
sites of the interval, extending its site values to the nested grids
by restriction from the finest one. This costs zero in the reference
because $M_j$ carries a gradient to the gradient of its site restriction
when endpoint connectors are included. It does not touch the held
sites. Use flat banks in which each selected normal line has just
one unheld interval. For the path portions lying over held links use
the return estimate of (CL) for each edge there. At an edge of a bank
choose the translation offsets in the normal direction towards the bank
interior, and take the connectors in that bank. The full common list of
$L^3$ translations can be shifted this way without changing its
multiplicities. Split the two banks for this argument. Consequently in
this representative
$$
 n_*\sum_l\sum_{e\in P_l^k}|A_{k,e}|^2
    \le C\sum_p|\theta_p|^2+
          C(\log i)^C n_*\mathcal Q_{\rm chain}.
$$
Here $P_l^k$ in the sum denotes the edge list. Indeed each path length
is bounded, its remaining unheld velocity is its sum less its held-side
portions, and the sampled sum bound follows from (PC) on the small
squares as above.

On these bounded-length paths the true right translated velocity differs
from the additive sum by at most $C\epsilon_i\sum_e|A_{k,e}|$ from
multiplication of the short link products. The transported first
derivative of $Z_l^k$ thus satisfies the matrix comparison following
(PC), plus this error, which is absorbed by the last display. The
second derivative of the measured log in these paths is bounded by
$C\sum_e|A_{k,e}|^2$ on its central chart. The term from differentiating
the observations twice in (PA) therefore has absolute value bounded by
$$
 C\mu\max_l|Z_l^k|\ n_*\sum_l\sum_{e\in P_l^k}|A_{k,e}|^2 .
$$
It is a small multiple of the form on the right of (PB) since
$\max_l|Z_l^k|\le(\log i)^C i^{-\rho}$ and $\mu n_*/X_i$ is small
by a power. This proves the same relative estimate for
$X_i\mathcal Q_{\rm chain}+\partial_A^2 P$ at the sample, in the
specified velocities. No derivative of a gauge chosen anew at the
perturbed field enters. The calculation is for the added term, and
does not choose a nonlinear gauge slice or assert a bound on its
Jacobian.

*Limit of this argument.* The change of measure supplies a positive
reference term at the long length $e_*$. It does not allow one to drop
the old angular second derivative. In particular one cannot bound an
arbitrary negative coefficient of size $g^{-2}$ by a small multiple
of the coefficient $\mu/a_k^2$ just constructed. The original
nonlinear action, including the mixed free-link directions, still has
to be compared in the same coordinates. The conclusion is stronger
than a single noisy measurement in that the whole partition is paid
for at once and its quadratic cost has been compared to the fine
angular averages.

<a id="lem-mixed-score"></a>**Compensating motions of the free links.**
The inverse estimate has a mixed version before the free links are integrated
out. Here it is useful to specify exactly which derivatives can be controlled
even for a field-dependent choice of direction.

Use the array in `lem-retained-join`. Freeze $\mathcal F$ on the good set
of (WTC). At the finite cutoff take the product group coordinates consisting
of $H_l^k$ and all the remaining links of $V_k$, omitting one pivot per
path. Indeed solving each ordered product for that pivot is a left and
right translation or inversion in Haar measure. The two changes at its ends
are fixed given $\mathcal F$. This is an exact Haar disintegration, with no
forest determinant. Use the group itself before passing to adjoint readings,
or sum over lifts for the quotient. The conditional joint law of these
variables has a strictly positive smooth density $p(h,y)$: integrate the
last chord kernel with its finer-history mixing law given $\mathcal F$.
One may also keep any subset of the remaining links in $y$, integrating
the rest. Denote the true angular marginal density by $p_0(h)$.
All inner products and means below are conditional on $\mathcal F$.

Write $E_a$ for the smooth extensions of the coordinate vector fields of
(WI), and take $v$ to be **any** vector chosen from $\mathcal F$. Allow
an arbitrary smooth vertical field $b(h,y)$ on the other group coordinates.
For $U=(\sum_a v_a E_a,b)$ put
$$
       T_U=-p^{-1}\operatorname{div}(pU),\qquad
       T^0_v=-p_0^{-1}\operatorname{div}_h(p_0\sum_a v_a E_a).
$$
Then
$$
 \mathbb E[T_U\mid h]=T^0_v,\qquad
 \inf_b\mathbb E T_U^2=\mathbb E (T^0_v)^2
                         = v^* I_{\mathcal F}v ,                  \tag{MI}
$$
where $I_{\mathcal F}$ is the exact score matrix denoted by $I$ in (WI).
The first equality follows by integrating the vertical divergence on the
compact group, so the difference of the squared norms is exactly the
conditional variance averaged over $h$. For attainment solve
$$
 \operatorname{div}_y(p b)
                  =p(T_{(v,0)}-T^0_v)
$$
at each $h$. Its right side has zero integral in $y$.
Apply the ordinary inverse Laplacian on mean-zero functions of the
remaining compact connected group, take its gradient with the sign
matching the displayed divergence, and divide by $p$. At the fixed
cutoff this is smooth by positivity and smooth dependence on $h$.
No uniform estimate on that inverse is needed for (MI). This works
on the full compact spaces and avoids boundary terms at the edges of
the angular log charts.

For example, put $S=-\log p$ and choose $b$ a constant combination of
invariant fields on the remaining groups, with coefficients depending
on $\mathcal F$ only. For the product of the angular coordinate metric
and a bi-invariant metric on $y$, the second derivative along the
corresponding paths, in the angular log chart, includes **both**
$2 S_{hy}''[v,b]$ and $S_{yy}''[b,b]$, with the angular Haar density
included in the potential. Its conditional expectation is
$\mathbb E T_U^2$ up to a negligible multiple of $|v|^2+|b|^2$ for
polynomially many coordinates. This follows from
$\mathbb E T_U^2=\mathbb E U(T_U)$ and the fact that the fixed flows
are translations of the chart variables and right translations of the
free links. The error is from leaving the chart, using the chord
derivative bounds. A general field-dependent $b$ has additional
derivative terms, which must not be discarded.

In particular let $w_l=\mathcal O_l v_l$ with the observed frames used in
(PA). Equations (WI), (WTC) and (MI) give
$$
 \inf_b\mathbb E T_U^2\ \ge\
 {c n\over(\log i)^C N}\sum_B m_B^2 |\overline w_B|^2 .           \tag{MIC}
$$
Use the proof of (WI) with the exact score matrix to avoid even the
chart error. The bound holds simultaneously for all $v$ at fixed good
data, including directions chosen after looking at all the observed
links. In particular the integrated mixed cost cannot cancel the
quadratic form (PA). For the velocities of the flat chain, combine
(MIC) with (PB) to obtain
$$
  X_i\mathcal Q_{\rm chain}+\inf_b\mathbb E T_U^2
       \ \ge\ (1-O(i^{-c}))\left(
            X_i\mathcal Q_{\rm chain}+\mu\sum_p|\theta_p|^2\right),
$$
when $v$ is chosen to give the transported path sums of (PB). This
last inequality includes the chain energy on the left. It does not
deduce that the score controls that additional energy.

*Directions depending on all variables.* Even when the angular component
of $U$ can depend on $h,y$, one has an exact inequality on the change
of the conditional mean of the observed coordinates. Write
$w=\mathcal O\,\mathbb E[U Z^k]$, where $U Z^k$ is the derivative of the
smoothly extended angular array. Integration by parts gives
$$
         w=\mathcal O\,\mathbb E[(Z^k-\mathbb E Z^k)T_U].
$$
Thus (WRP) controls every smooth component of $w$ with the full mixed
cost $\mathbb E T_U^2$ on the right as a squared norm. For a gradient
field $U=\nabla f$ in a fixed smooth product metric that cost equals
$$
 \mathbb E\big[\|\nabla^2 f\|_{\rm HS}^2+
        (\operatorname{Ric}+\nabla^2 S)(\nabla f,\nabla f)\big],
$$
with $S$ relative to its volume. This follows by integrating the
Bochner identity for $\Delta-\nabla S\cdot\nabla$; the first derivative
of $S$ cancels under integration. The formula includes the sign of
the mixed term without assuming convexity. It controls the squared
mean displacement. The mean of the squared displacement is different:
a divergence-free field, for instance, has $T_U=0$ but may move the
angles. Thus (MI) cannot be applied with a random angular velocity
inserted as if it were constant in the conditional integral.

<a id="lem-graded-local-law"></a>**Local log densities for the retained history.**
Here we need only a polynomial bound on three derivatives. This allows a
local construction before addressing the much stronger comparison of
Hessians in `est-graded`. On a fixed compatible period take the retained
history of `lem-beyond-mass` with the following convention on its boundary.
At each reverse step take whole blocks in the one-step forest coordinates.
Include the frame variables of the incident trees. Enlarge the parent
region by $C(\log i)^4 a_{j-1}$ beyond the required predecessors, also on
the lateral boundary. Include all links in the coarsest enclosing box.
The thickness condition is unchanged up to an increase in the fixed
logarithmic powers by geometric summation. Take all retained levels below
the last bare index, as allowed in the ordered limits. This enlarged
history admits a probability law within negligible joint variation with
the following properties:

1. Its density relative to product Haar is strictly positive and smooth.
   Its logarithm is a sum of functions of individual neighbourhoods of
   radius $O((\log i)^4)$ in adjacent mesh units, with polynomially many
   top variables in $\log i$ at the coarsest level.
2. In a fixed mesh neighbourhood the number of summands meeting one
   link is bounded by a fixed power of $\log i$. Through order three
   their log derivatives in unit group directions are bounded by a
   fixed power of $i$ independent of the polynomial size of the entire
   region.

Use this assertion with a coarsest mesh comparable to the diameter
divided by a logarithmic power, and all mesh indices $i+O(\log i)$.
The law is on the enlarged history; taking a further marginal need not
preserve the derivative locality.

*Construction of each factor.* Use precisely the forest of the straight
step [IV 1705](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1705),
retaining the incident trees in full. In forest gauge write $U$ for the
nontree input coordinates at $j$ and $V$ for the complete output at
$j-1$. A change of site gauge at the coarse sites is extended constantly
down each tree. The other site frames are independent Haar given $U,V$:
their changes fix the output and the conditional kernels are equivariant.
All paths inside a tree have bounded length at this fixed step. We
write $X=X_j$ and $l=\lceil(\log i)^2\rceil$ below. The index $j$ is
$i+O(\log i)$.

Order the retained nontree inputs. For a group $A$ of them in a cube
of side at most $l$ let $E$ be **all** the earlier retained coordinates.
We construct a normalised kernel of $A$ using only $V$ and $U_E$ within
$O(l)$ of this cube. One can take a single nontree link for $A$. In
particular we do not need a claim of pointwise locality for the conditional
law at every earlier configuration.

Take the cube of radius $4l$ around $A$ in output units, and let $F$
be all its nontree coordinates other than $E$, including the unobserved
ones. There is a fixed enlargement for the tree stencils. Initially
condition on $V$ and **all** inputs outside $F$, as well as on any
choice seeds of the forward step. The seeds specify the real decisions;
integrate them back at the end. Take a tree gauge of the output in the
cube of radius $12l$, and extend it to the input roots. Use this same
frame while varying $U_F$. On the high-probability set described below,
the input forest links and the output links throughout this enlargement
have logs of size at most $l^{C_0}/\sqrt X$, with $C_0$ fixed. Indeed
the output paths have elementary fillings of polynomial size in $l$.
In forest gauge compare each intertree input link with the output
between its two roots via bounded paths, plaquette discrepancies and
the last chord. For paths of more than one coarse edge sum the boundedly
many such comparisons. The drift displacement is bounded by the
summable defect convolution of
[IV 1961--1972](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1961).
Use `lem-single` on the enlarged boxes and the chord tail. The probability
cost is under the original law, before any of the conditionings.

*Regular completion for differences.* Keep the values of both arrays
out to $9l$ in these gauges and put identity beyond, using full incident
trees. Write $S_*$ for minus the log input density plus the chord action
at this completion, including the log-coordinate Haar term on integrated
variables with the negative sign. Subtract constants independent of the
changed variables. For the density we may use the cover action and
ordinary records with the finite-period errors omitted. Use the full
passing formulas for the completed input and output. For a radius
$\rho=l^{C_1}/\sqrt X$ with $C_1$ sufficiently large after $C_0$, permit
every $U_F$ log to range in its ball of radius $\rho$.
The completed fields still pass on this product. In particular the
fixed threshold in
[IV 1740](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1740)
uses the ordinary rule throughout the affected neighbourhood.

For any two choices in that product the difference of the original
conditional log weights differs from the difference of $S_*$ (with
the negative sign for log weights) by at most
$$
           i^{C_2}e^{-c l}+C|\Lambda_j|e^{-c j^{24}} .             \tag{RC}
$$
Here $\Lambda_j$ in the second term is the original fixed physical
period in $j$ units. The following details matter in (RC).

* On the original input require the sparsity of `p-mandatory` and
  the absence of fixed-threshold defects within $j^{40}$ meshes of
  the cube. Use the simultaneous count of `p-sparse` on the period
  and the local one-plaquette bound on this polynomial enlargement.
  These conditions on the exterior can be imposed by first filling
  the small central box by its regular completion. They persist when
  the integrated coordinates vary over their balls: no plaquette
  touching such coordinates can acquire a failure. All mandatory
  components at their original radii are therefore outside the
  changed set. Their short factors cancel in the ratio by
  `p-mandatory`. Discarding them by truncating the mandatory
  polynomial at logarithmic radius would be invalid.
* In the remaining scalar exponent the two inputs and their
  completions agree to the required margin. The short records
  touching the changed set coincide, and the sum of the tails is
  bounded by incidence at that set, not by the number of sites in
  the period. Use [IV 3084--3088](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3084)
  and the closure at [IV 3204](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3204).
  The comparison is of values at physical arguments. Only on the
  **passing completion** may one take derivatives using fixed
  auxiliary centres. For that assertion use the passing identity
  on repeated periods in [IV 3155](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3155):
  the cover sum is independent of the allowed auxiliary choices.
  The support comparison is the same subtraction on common
  determining sets as the fold at [IV 3140--3144](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3140).
  No factor of a mandatory coefficient is averaged separately.
* In the chord sum a centre near $F$ agrees with its completed value
  up to the exponential tail to the edge of the completion. Farther
  out compare the two changes, using decay with distance to $F$.
  The ordinary map has bounded range; the implicit drift and flow
  have summable exponential tails by the weighted contraction with
  fixed decisions. Exterior decisions are unchanged and a changed
  neighbourhood is strictly passing. Summing the two tails, with
  the factor $O(X)$ in the derivative of a chord log, gives the
  first cost in (RC). The normaliser of each chord is independent
  of its centre.

The exceptional probability in this comparison is negligible: the
extra restrictions on the exterior and earlier links follow from
the indicated joint event. In replacing a conditional law by its
restriction to the small product one pays twice the conditional
outside mass, whose **mean** is negligible by the very same argument.
No bound for a prescribed rare exterior has been used.


*Eliminating the artificial exterior.* Let $H$ be the full flat
Hessian of the input action and chord term **divided by $X$**, omitting
the bounded corrections. It acts on input forest links and output
links together. Only the input principal part is asserted to be
strictly positive. At zero the input Hessian is the second variation
at fixed output of the action difference of IV: the outgoing term
is constant in this variation and the site divergence sums to zero.
The proof at [IV 2818--2836](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2818)
first differentiates the real inequality at the full regular saddle
and then uses localisation on passing boxes. Thus
$H_{FF}\ge c\,1$ for every choice of $E$, including an arbitrary
prefix. Its inverse has exponential row bounds: conjugate by
$\exp(\gamma d(\cdot,o))$, use the small norm of the difference and
sum the resulting entries at a smaller exponent. The loss is
independent of the shape of $F$. The partial minimisation in
[IV 2843--2896](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2843)
does not identify a conditional Gibbs law with its minimiser. It
leaves the declared coordinates fixed, uses the extension only to
estimate the quadratic cost, and pays the tail before reassembling
the separate marginals at [IV 2898--2909](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2898).
Here we use the principal inverse estimate and perform the normalised
integrals explicitly.

On the completed product the difference of the Hessian from $XH$
has exponential row bounds $C X\rho$ on a ball enlarged by a fixed
factor. For the classical part differentiate the analytic equations
on the small chart. The linear part of the compensated map in
[IV 1858--1868](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1858)
is the middle average, with bounded row and physical column sums;
each nonlinear derivative costs a summable mesh factor. The source
contraction of [IV 1880--1886](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1880)
therefore gives weighted bounds for one additional derivative on
a smaller ball. Use the uncompensated endpoints when restoring the
forest coordinates. For ordinary scalar corrections, fixed-anchor
Cauchy estimates on the passing completion cost $O(1)$ in the same
rows after reducing the support exponent. Bounded coordinate
Jacobians cost $O(1)$ as well. These arguments differentiate neither
a real selector nor a mask. The total first derivative at the flat
arrays vanishes by simultaneous conjugation and absence of a fixed
Lie vector. The identity here is for the sum; the individual centre
columns need not vanish, as in the relocation in
[IV 2873--2881](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2873).

Use the Taylor remainder clip of `lem-layers` for this local potential
on the joint active coordinates, leaving the quadratic unchanged.
It gives a smooth extension $S^{\rm ext}$ on Euclidean coordinates.
At all retained parameter values of size $l^{C_0}/\sqrt X$ the
conditional law in $F$ has negligible mass outside the product of
radius $\rho$. Indeed its Hessian there and throughout the extension
is between $cX$ and $CX$ in the integrated variables. The minimum
is within $C l^{C_0}\sqrt{N_{\rm loc}/X}$ of zero by the derivative
at zero and the mixed bound. Here $N_{\rm loc}$ is a fixed power
of $l$ counting coordinates in the completion. Compare the tail
and the normaliser with the upper and lower quadratic bounds about
this minimum, choosing $C_1$ with $X\rho^2\gg l^{2C_0}N_{\rm loc}$.
All choices are made at fixed $C_1$ before taking $i$ large.
Thus (RC) compares the block conditional in integrated variation
to the law obtained by integrating $F\setminus A$ in $S^{\rm ext}$
and dividing by its integral over $F$.

Write $G_{F\setminus A}$ and $G_F$ for the two negative log integrals.
By (LS), for each, the Hessian is the Schur complement of $XH$
for that elimination plus an error bounded entrywise by
$C X\rho e^{-c'd}$, where $d$ is the separation in step units.
In particular the mixed Hessian between $A$ and an input fixed
outside $F\cup E$ is $O(X e^{-c'l})$. Interpolate just these outside
inputs to zero, **keeping the same output gauge and the earlier
coordinates in the box**. The oscillation of the resulting change
of $G_{F\setminus A}$ over $A$ in the ball of radius $\rho$ is at
most $C N_{\rm loc}^2 X \rho^2 e^{-c'l}$. It is the oscillation
which matters; the possibly large additive constant disappears on
normalising. The tail bound applies at both ends. This proves that
the kernel
$$
   \exp\{-G_{F\setminus A}(V,U_E,u_A;0)+G_F(V,U_E;0)\}\,du_A       \tag{RK}
$$
uses only the indicated local arguments and costs negligible averaged
variation. The zero stands for the unobserved exterior input in the
chosen local gauge. One may set the exterior part of $E$ away from
the box to zero by the same comparison. The conditional expectation
onto the preceding retained history contracts this error. Replace
from last to first, so the preceding variables in the cost always
have their original law.

*Smooth group kernel and the flat input block.* On the good parameters
return (RK) to the group with the exponential chart. More explicitly
multiply its Euclidean density by a smooth product cutoff one up to
$\rho$ and zero past $2\rho$, divide by the Haar Jacobian on that
chart, add the positive constant $\exp(-l^{C_3})$ and renormalise.
Choose $C_3$ larger than the powers bounding the absolute log density
on the inner chart. A cutoff with polynomially bounded log derivatives
after this addition can be obtained from a smooth step equal to
$\exp(-1/t)$ near its vanishing end: where the cutoff is at least
$\exp(-2l^{C_3})$ its first three derivative ratios cost polynomial
powers of $l$; below this value the added constant absorbs the
derivatives. Apply the bound per coordinate before the polynomial
count. To make the definition global in the retained parameters
extend their tree-gauged logarithms smoothly, equal to the identity
in the required inner ball and clipped within a fixed multiple of
$l^{C_0}/\sqrt X$ (increase the fixed constants in the tail estimate).
The output tree is fixed on this box; gauging by its products is
smooth, and residual simultaneous conjugation preserves the construction.
The conditional law of the nonroot forest frames is Haar. On all
charts polynomial third derivative bounds follow by differentiating
the two integrals: derivatives of $S^{\rm ext}$ grow at most polynomially
in the integration coordinates with polynomial coefficients, and the
uniform quadratic bounds and convexity give polynomial moments.
For example integrate the divergence of
$(u-u_*)|u-u_*|^{2p-2}$ at the conditional minimum $u_*$, using the
lower Hessian bound. This gives the moments recursively with factor
$(N_{\rm loc}+2p-2)/(cX)$. In the inner chart the cutoff normalisation
and floor affect the first two derivatives negligibly by the same
tail estimate at a larger moment order.

The input Hessian of the block log kernel in the regular chart is
therefore the **difference** of the two Schur complements just
described, up to $O(X\rho)$ in decaying rows and the bounded Haar
term. There is no division by a probability of a complete prescribed
input. In particular for the Gaussian conditional law at fixed output
one can sum the flat blocks without accumulating a correction per
omitted variable. To see this, eliminate on the whole lattice all
inputs outside the prefix enlarged by $A$, and then all inputs outside
the prefix alone. Subtract the resulting quadratic forms on the
prefix and $A$. This gives exactly the conditional quadratic term
for $A$ given the prefix. Its rows involving $A$ are exponentially
local by the principal inverse estimate. Replacing the full free
set by $F$ changes these rows by $O(e^{-c l})$ in row sum: in the
inverse equation extend the restricted solution by zero and apply
the full inverse to the residual on the removed sites, which are
at distance at least $c l$ from $A$. One uses the exponential
row and column bounds on both inverses. The whole conditional
quadratic, including the prefix-prefix block, is determined by those
rows: if the $A,A$ and $A,E$ blocks after the first elimination are
$D,C$, its matrix is the square
$\|D^{1/2}(u_A+D^{-1}C u_E)\|^2$ in Hessian convention.
Here $D\ge c\,1$ in the strength-divided units. The same reasoning
includes the output as a parameter in the flat expression. The
untruncated conditional terms telescope in sampling order to the
quadratic of the retained input marginal at fixed output. These
comparisons concern one step; they do not prove spatial inverse
estimates for the whole graded form.

Locality of each normalised block kernel proves the claimed count
of incidences. Its coordinate changes consist of products on paths
of length at most polynomial in $l$, including the output tree.
Only a polynomial in $l$ such factors can meet one variable. Keep
the top marginal exactly and use the last chord to bound its first
three log derivatives as it involves only polynomially many links
in $\log i$. This completes the construction. $\square$

<a id="lem-increment-sum"></a>**The flat part through all reverse steps.**
For the straight Wilson sequence there is a stronger use of the
stationarity and normalisation proof in IV than a separate comparison
of the precisions at successive levels. We work away from a change
of blocking convention, in particular in the common straight regime
for the ordered limit at fixed indices. Use the genuine coarsest
flat marginal as top reference. The statement below identifies the
reference quadratic of the local kernels. It does not differentiate
the error in (RC).

Let $q_j$ denote the Hessian of the unscaled classical action on the
input grid of a step, $M_j$ its linearised forward map including the
drift, and $s_j$ the chord parameter in strength-divided units. Write
$q[a]$ for a quadratic value without the factor $1/2$. At fixed
classical weights set
$$
  B_j[u,v]=q_j[u]+s_j^{-1}\|v-M_j u\|^2-q_{j-1}[v].
$$
Use a combined step if necessary, retaining the intermediate noises
or taking their quadratic marginal. The identity
$$
           \min_u \big(q_j[u]+s_j^{-1}\|v-M_j u\|^2\big)
                       =q_{j-1}[v]                              \tag{NT}
$$
is exact before extraction. Indeed at the regular saddle the row sums
of $F_{ye}$ in [IV 2703--2707](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2703)
are the changes of the owned energies and the column sums are the
stationary chord costs. Their difference sums to zero. Nesting therefore
identifies the stationary value with the outgoing action. Take the
second variation of this identity, using the principal gap at fixed
output and the differentiable saddle of
[IV 1870--1884](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1870).
The linear variation of the input minimiser solves the normal equation
obtained by differentiating stationarity. Thus its value is precisely
the quadratic minimum. In the common convention use the fixed-period
limit of the same identity [IV 2782--2784](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2782).
In particular $B_j$ is nonnegative and vanishes at the linear conditional
mean. The subtraction of $q_{j-1}$ is also the Hessian contribution
from normalising the quadratic reverse kernel. This is why a change
in strength must be applied to this entire difference.

Let $J$ be the coarsest index and $m$ the finest retained index.
The straight construction uses one class, by
[IV 3159--3167](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L3159).
In a window of $O(\log i)$ steps with the same classical prescription
define on complete grids
$$
 Q_{\rm rev}= X_J q_J+\sum_{J<j\le m} X_j B_j,\qquad
 Q_{\rm unit}=q_m+\sum_{J<j\le m}s_j^{-1}\|v_{j-1}-M_jv_j\|^2 .
$$
The unit-strength sum telescopes by (NT). Hence
$$
       (1-\delta)X_m Q_{\rm unit}\le Q_{\rm rev}
                      \le(1+\delta)X_m Q_{\rm unit},
       \qquad \delta\le C(1+\log i)/X_m .                          \tag{NS}
$$
Take the largest relative change of the strengths in the window and
use nonnegativity term by term. The same inequalities hold after
fixing any homogeneous link constraints and minimising over all
omitted links, since the competitors on both sides are identical.
There is no factor proportional to the number of retained links.
This argument does not equate classical forms on opposite sides of
the switch. For fixed indices the switch recedes past the window
in the ordered limit.

*Comparing the local quadratic kernels with the marginal.* Here
one must still check that zeroing missing output coordinates in
the local construction does not alter the flat part to leading order.
Use (NT) to generate the full linear chain in reverse order with
precisions $X_j B_j$ at fixed output. At each step use input forest
coordinates, with the forest edges fixed by gauge. On the top
retained graph choose a spanning tree. All assertions in this
paragraph are for the linear quotient coordinates: zero-tree edges
and the new nonroot frames are not additional random curvature
coordinates. The coarsest ambient field can first be drawn in
the gauge-fixed inverse on the cover and then brought to this local
tree. Equivalently use periodic inverses off the harmonic modes.
A common flat period mode restricts to a gradient on the contractible
patches and the deterministic map carries it to the same nested
gradient. It drops out of the retained cycles. In the periodic
description use the corresponding periodic forms throughout (NT).

All the required input links in this full chain have second moments
bounded by a polynomial in $i$ in these frames, uniformly in the
period. At the top, the diagonal of the transverse inverse is
bounded by summing the inverse-square symbol in four dimensions
with the zero mode removed. The top tree costs only its path lengths.
The gauge change there may be extended as zero for the gauge
parameter at other sites. At a reverse step the unconditioned
forest-input covariance at fixed output is bounded by the principal
gap. Its mean is a matrix of bounded absolute row sums times the
output, from the exponentially summable inverse and mixed rows.
Thus the largest root mean square grows by at most a fixed factor
plus a constant per level for $O(\log i)$ levels. For comparisons
on translated boxes these moment bounds also suffice after a local
tree change of polynomial length in $\log i$.

For every block $A$ form the exact centred and standardised
innovation in the complete linear chain, conditioning on **all**
of $V_{j-1}$ and the earlier retained inputs $E$. These vectors,
together with the whitened top marginal, are independent standard
normal vectors. Indeed the conditional law of each is constant
given the preceding variables, including the complete coarser
levels. The exact mean and precision use the first Schur complement
in the proof of (RK). In particular the dependence of a block on
distant entries of the complete output and prefix has exponentially
decaying rows. The conditional residual is invariant under the
linear site change used in the local output tree: applying a gauge to
the prescribed output and input observations adds the same gradient
to both the conditional mean and the input at $A$. This uses the
**uncompensated** endpoint rule of [IV 1724](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L1724).

On this same full draw evaluate the corresponding innovation using
the flat part of (RK) with exterior set to zero. It depends only on
the retained history. By the restricted inverse comparison there,
the differences of the block coefficients have row sum at most
$i^{C}e^{-cl}$, $l=\lceil(\log i)^2\rceil$. This includes the
standardising square roots by the positive spectral lower bound
and the square-root resolvent formula. The second norm of the error
is negligible by the preceding moment bounds. Only a polynomial
number of blocks occur. This compares each innovation **on the
original full draw**, so no product of inverse triangular matrices
in the sampling order is needed.

Let $W$ be the retained linear coordinates with covariance $\Sigma$
and $L W$ the stack of local innovations. The stack has the same
dimension as $W$. Coupling to the exact standard stack gives
$\|L\Sigma L^*-1\|\le C_q i^{-q}$ for every $q$ by Cauchy-Schwarz.
Thus $L^*L$ is between $(1\pm C_q i^{-q})\Sigma^{-1}$ by congruence.
This proves that the flat part of the normalised local reverse
integrals, with the indicated top reference, satisfies (NS) on
the retained variables up to negligible relative errors.

*Returning to a small common frame.* The block calculation on passing
inputs also gives a comparison of the reverse part of the joint
Hessian in unscaled link increments. In a compatible frame with
link logs $O((\log i)^C/\sqrt{X_m})$, the local output tree and the
changes to forest variables have lengths polynomial in $\log i$.
Their first derivatives differ from their flat linear maps by
$O((\log i)^C/\sqrt{X_m})$ and their second derivatives are bounded
by a logarithmic power, by differentiating the products. The block
log gradient on the regular chart is $O((\log i)^C\sqrt{X_m})$:
use the Hessian bound along the segment from zero and the zero
first derivative of the normalised block at the identity by common
conjugation. The derivative of the coordinate change therefore
contributes at most this same order to the Hessian. The flat linear
maps give exactly the innovations used above. On summing by incidence
the absolute Hessian row error in the reverse part is at most
$C(\log i)^C\sqrt{X_m}$ with range polynomial in $\log i$ in the
two adjacent grids. This comparison is in ordinary link coordinates
before a nonlinear gauge slice is imposed. It is not a small relative
bound in directions of zero or nearly zero free energy. Those are the
directions for which (GW) and the angular estimates matter.

<a id="lem-coherent-shift"></a>**A pointwise bound from two opposite shifts.**
One can go beyond the conditional mean in (MI) for a prescribed motion
over a sufficiently large square. The following distinguishes the actual
normalised angular marginal, for which we obtain a finite difference,
from the smooth local law of `lem-graded-local-law`, for which the
derivative estimate gives a Hessian. The distinction concerns the law
being differentiated, not just the exceptional probability.

Use $H_l^k$ from `lem-retained-join`, on a square of side $S=m_B R$.
Write $M=m_B^2$, $R/g\asymp\sqrt n$ and $\ell=1+\log i$.
For a vector array $v$ on this square in the common observed frame let
$$
            M^{-1}\sum_B |v_l|^2=1,\qquad
                    \sum_B|\nabla_B v|^2\le \ell^a .
$$
Outside the square take zero angular velocity. Move $H_l^k$ by right
multiplication with velocity $\mathcal O_l^{-1}v_l$ in the local frame;
here $\mathcal O_l$ denotes the adjoint matrix. The group coordinates
have product Haar reference. The estimates below allow $v$ to be chosen
from the fine data. The bound on the internal differences only is used,
so a constant array on the square is included. By the cosine estimate
in (PC), $\sup |v_l|\le C\ell^{(a+1)/2}+1$.

Let $t=\ell^b/\sqrt{nM}$ for a fixed $b$ sufficiently large depending
on $a$ and the powers in (WT). Assume $S/g$ grows by a sufficiently
large power of $i$. At a sample of the true joint angular law given the
fine data, writing $S^0$ for its negative log density relative to Haar,
$$
        S^0(h\exp(\pm t\mathcal O^{-1} v))-S^0(h)\ge \log i         \tag{FD}
$$
outside negligible probability for each such prescribed fine-data
choice. In this statement the other rotations may be held fixed
when choosing $v$ as well, provided they are not moved and the choice
is measurable from these variables and the fine data.

Here is the derivative assertion. Take the retained history in the
smooth normalised law of `lem-graded-local-law`. Change one pivot
per joining path to $H_l^k$ as in (MI); conditional on the fine data
this has exactly the Haar Jacobian. Let $x=(h,y)$ denote these angular
coordinates together with the other unheld group coordinates. Write
$S$ for the joint negative log conditional density. Consider a prescribed
motion
$$
             x\longmapsto T_t x=x\exp(tU(x)),\qquad
             U=(\mathcal O^{-1}v,b_{\rm free}).
$$
The velocity is taken at the starting configuration, not recomputed
along the curve. It may depend on the sample under the following
bounds. At fixed fine data use a smooth vector field with polynomially
bounded component magnitudes and operator norm of its first derivative,
supported on at most $i^{C_1}M$ coordinates. These powers must be
fixed independently of the power in $S/g$ (here $S$ in $S/g$ is
the physical side). The angular normalisation and difference bounds
are needed at the starting sample. The support bound can use a fixed
set of that size containing the changed coordinates. Let $A$ be the
matrix of derivatives of the Lie algebra components of $U$ in the
left-invariant frame, with the input in the column index, and
$B=\operatorname{ad}_{U}$ blockwise. Then for sufficiently large
$S/g$ as a power of $i$, outside negligible probability,
$$
    {\rm Hess}\, S(U,U)+\operatorname{Tr}(A^2-B A)
                   \ \ge\ {n M\over\ell^{2b}} .                  \tag{PH}
$$
The Hessian is for the product bi-invariant metric. In particular
the left side includes the full mixed term in the original action
of the retained approximation, with no added penalty. When $U$ is
constant in the moved coordinates, including when it is chosen
using the unmoved coordinates only, the trace vanishes. It also
vanishes for strictly triangular shears between groups of variables.
For gradient fields $A-A^*=B$ by the Lie bracket, so the correction
is $\|A\|_{\rm HS}^2$, the derivative term including the group
curvature. The correction need not vanish for a free velocity chosen
by solving a linear equation with field-dependent coefficients.

*Proof.* Let $G$ be the event of the individual log bounds of
`lem-retained-join` and the simultaneous sample bounds of (WRP).
It has negligible complement in both the original and the smooth
replacement law. For $x\in G$,
$$
    \left|M^{-1}\sum_B
             \langle v_l,\mathcal O_l Z_l^k(x)\rangle\right|
                        \le C\ell^{C_2+a/2}/\sqrt{nM}.
$$
Here it is crucial that the bound is simultaneous in the array used
for pairing. The same estimate holds with $Z^k(T_t x)$ if that point
also lies in $G$, using the **old** $v$. The estimator, observed
transports and fine data are unchanged. By the product rule for the
log near the identity,
$$
 M^{-1}\sum_B\langle v_l,\mathcal O_l
              (Z_l^k(T_t x)-Z_l^k(x))\rangle
      = t+ O\big(|t|\max_B|Z_l^k(x)|+t^2\sup_B |v_l|\big).
$$
This includes both signs of $t$. The error is $o(|t|)$ and the two
bounds on the means are incompatible for $b>C_2+a/2+2$.
Thus $T_t(G)$ misses $G$ on the portion of $G$ with the prescribed
normalisation. This uses the measured orientation, not linearisation
of the probability density.

For any diffeomorphism preserving the fine data set
$J_t=|\det dT_t|$ relative to Haar. On the good starting points whose
images leave $G$, the mass of those with
$S(T_t x)-S(x)-\log J_t<q\log i$ is at most $i^q\mathbb P(G^c)$
by change of variables, first conditionally and then in the joint
law. This proves (FD) on the marginal by taking translations with
unit Jacobian. The same change of variables applies at both signs
in the retained law, for every fixed $q$. It requires no independence
of the angular components.

For completeness, in the left-invariant frames the derivative matrix
of $T_t$ is
$$
        e^{-tB}+\int_0^t e^{-s B}\,ds\,A.
$$
For $|t|$ times the polynomial derivative bound sufficiently small,
this is nonsingular all along the homotopy to the identity. The map
on the compact connected product is a covering of degree one, hence
a diffeomorphism. The adjoint exponential has determinant one and
$$
 \log J_t=t\operatorname{Tr} A+
        \tfrac12t^2\operatorname{Tr}(B A-A^2)
                           +O(i^{C_3}M|t|^3).
$$
Use the moved principal block for this determinant: the other output
coordinates are unchanged. The degree of the polynomial here depends
only on the prescribed bounds. The change to the path pivot uses only
boundedly many links, with the measured frames fixed. Hence the third
derivative of $S(T_t x)$ is at most $i^{C_4} M$ by the local density
construction. Only summands meeting a moved coordinate enter.
Consequently the sum for opposite signs of the two log density costs
with Jacobians is exactly $t^2$ times the left side of (PH), up to
$C i^{C_5}M |t|^3$. Increasing the fixed power in $S/g$ makes this
error $o(1)$ since $\sqrt{n M}\asymp S/g$. Using $q=1$ proves (PH).
The use of the full density in this Taylor step is essential. The
same polynomial bound times $M$ on third derivatives is not implied
by disintegration for the angular marginal. $\square$

The exceptional event here is for a preassigned motion or a polynomial
list of such motions. For a fixed-dimensional family of constant
velocities after conditioning on unmoved data, a polynomial net
gives uniformity using the deterministic polynomial second derivative
bound. This argument does not take a net in the entire growing space
of compensating velocities. It gives no right to replace the left
side of (PH) by the pointwise minimum over those velocities without
accounting for their dependence on the sample.

<a id="lem-vertical-cost"></a>**Which second variation survives integration.**
The determinant term in (PH) has an exact interpretation, also at a
fixed angular value. Here no derivative of a small variation-distance
error is taken. Write $S(h,y)$ for the smooth negative log joint density
in angular and other link coordinates, with the fine data fixed. Let
$S^0(h)=-\log\int e^{-S(h,y)}dy$, with Haar reference. For a given
$v$ held fixed in the angle variation, take
$$
 (h,y)\longmapsto(h\exp(t v),\,y\exp(t b(y))).
$$
The free velocity may be selected at the given $h$. Put $A_b$ for its
matrix of left-invariant derivatives and $B_b=\operatorname{ad}_b$.
Then
$$
\begin{split}
  \partial_v^2 S^0(h)
    =\inf_b\,\mathbb E_{y\mid h}
       \left[{\rm Hess}\, S((v,b),(v,b))
                    +\operatorname{Tr}(A_b^2-B_bA_b)\right] .     \tag{VC}
\end{split}
$$
In particular the positive correction for a gradient motion in (PH)
is needed in this infimum.

Indeed change the variable $y$ in the integral by the displayed flow
with frozen initial velocity. The first variation of minus the log
integrand including its Jacobian is
$T_b=\partial_v S+\partial_b S-\operatorname{div}_y b$.
The second variation is the expression in brackets, by the determinant
calculation in `lem-coherent-shift`. Differentiating the log integral
therefore gives the bracket mean minus $\operatorname{Var}_{y\mid h}T_b$.
For attainment set $p=e^{-S(h,\cdot)}$ and solve
$$
   \operatorname{div}_y(p b)=p(\partial_v S-\partial_v S^0).
$$
The right hand side has zero integral. On the connected compact space
one may take a gradient solution by solving the weighted scalar equation.
The coefficient is smooth and strictly positive at each finite cutoff.
This gives $T_b=\partial_v S^0$ identically. With $b$ a gradient the
squared derivative in the left-invariant frame equals the squared
covariant Hessian of the scalar potential plus the Ricci form on its
gradient. This is the free-variable Poisson equation in `lem-cov`
with the angular parameter held. For an angle-dependent choice of $b$
the derivative of $b$ in $h$ does not enter the determinant: the angular
output does not depend on $y$. The calculation also works with the
other angular coordinates fixed throughout.

*An application with a growing number of integrated variables.*
In the local retained law of (RK), after the path pivots have been
changed to joining coordinates, separate the remaining variables
into a retained set and groups $F_\alpha$ with no common summand
of the negative log density between distinct groups. Suppose a group
and its incident factors have size at most $i^{C_6}$, and each moved
retained variable meets at most $i^{C_6}$ groups. This applies, for
example, to integrating the interiors of boxes of side $i^\delta g$
along the opening with the following explicit choice. Use levels at
mesh comparable to $g$ or coarser, up to mesh $i^{\delta/2}g$, and
leave the other levels fixed. At each of these levels leave a boundary
strip of physical width $C(\log i)^{C_7}i^{\delta/2}g$ inside each
box, where the power dominates the interaction ranges in
`lem-graded-local-law`. Keep the joining coordinates. At a path
meeting a strip leave all its other coordinates in the strip too.
A bounded enlargement covers the incident forest trees. Thus no
factor sees two interiors. There are at most $C i^{4\delta}\log i$
variables per interior at these resolutions, independent of the
number of boxes.

Integrate **all** $F_\alpha$ with their true conditional normalisations
in this retained model. The resulting log density is the sum of the
untouched terms and one negative log integral per group. Each such
integral has polynomially bounded first three log derivatives, with
a power independent of the number of boxes. To see this, let $s(t)$
be the sum of the incident actions for one group in a given variation.
The first three derivatives of its negative log integral are
$$
 \mathbb E s',\qquad
 \mathbb E s''-\operatorname{Var}s',\qquad
 \mathbb E s'''-3\operatorname{Cov}(s',s'')
            +\mathbb E(s'-\mathbb E s')^3 .
$$
Use the local bounds of (RK) and the polynomial count **within this
group**. This includes the covariance and third cumulant; none has
been assigned a sign or dropped. Summing over the groups incident
to a motion as in (PH) still gives a bound $i^{C_8}M$ for the third
derivative. Hence (PH) holds for this partially integrated density,
if the angular square exceeds the resulting fixed power threshold.
Its angular event is the same, since no joining variable was removed.
For a pure angular motion this proves the pointwise lower bound with
all the interior Schur and covariance contributions included, at
the remaining boundary values on the good set. By (VC) it controls
the infimum over **all** the vertical motions of the removed groups
without a net in their growing dimension.

*The remaining restriction.* One cannot delete the strips in the last
paragraph by cancellation of the normalisers. The next integration
has overlapping neighbourhoods. Bounding the third cumulant by the
cube of the total number of contributing terms would lose the
factor $M$ needed in (PH). The principal inverse at [IV 2832](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2832)
is an inverse for a one-step precision at fixed output. It is not
the inverse of this last conditional Poisson equation. In particular
the pointwise bound in (PH) cannot simply be integrated at the
minimiser of (VC) for the full remaining system: a bound for this
specific motion and its vertical derivative uniform in the square
size has not been shown.

<a id="lem-connected-integration"></a>**Removing the spatial separating strips on consecutive levels.**
For the retained law one can remove the restriction to separated boxes
in `lem-vertical-cost` over a fixed small multiple of $\log i$ consecutive
steps. The point is to estimate the third *connected* moment after
conditioning on the coarse output, using the proof of the principal
inverse bound. Counting all triples of summands would not work.

Use (RK) with the following fixed choice of radii. In the reverse
construction take the inner parameter window of radius $i^{2\eta}/\sqrt X$
and the larger Taylor window of radius $i^{3\eta}/\sqrt X$, with
$\eta>0$ sufficiently small and fixed. All fixed logarithmic margins
between the two fit. The proof is unchanged: the larger radius tends
to zero by `p-strength`, the Gaussian tail at the larger radius pays
the logarithmic number of variables and the perturbation of the
strength-divided Hessian on the chart is at most
$(\log i)^C i^{3\eta}/\sqrt X$. In the construction on the group choose
the logarithm of the floor more negative than the largest polynomial
log cost on the larger chart, for example $-i^{8\eta}$ for large $i$.
The bounds through order three remain polynomial in $i$, independently
of the diameter exponent. Nothing about the fine-data probability is
weakened by increasing the radii. In the proof of (RC) one still restricts
the **actual conditioning data** to the original smaller good event
and compares on balls within the regular domain.

Take consecutive levels $j_0+1,\ldots,j_0+p$ with $p\le c_0\log i$.
Keep the output at $j_0$ and all the other levels. Within the indicated
levels keep the one-step tree links, and integrate any subset of the
nontree inputs. Do not integrate any coordinate of the fine data, or
any link of the paths changing to the angular coordinates. This last
condition keeps the path chart independent of the integrated variables.
The statement also holds simultaneously for disjoint such intervals
separated by at least one retained level. The spatial support of the
integrated variables at each indicated level can be **the entire
available region**, with arbitrary holes for the retained coordinates.
For sufficiently small $c_0>0$ the conclusion (PH) holds on the resulting
marginal law, for the same type of motions in the remaining variables
and a sufficiently large fixed lower power in $S/g$. The assertion is
for a chosen pattern of integrated links, or polynomially many such
patterns, not a simultaneous assertion over all subsets.

*Conditional chart.* Condition on all remaining coordinates $x$.
The enlarged retained history has, off negligible probability, the
common small frames of `lem-nested-frames` and all the one-step
comparisons with the deterministic segments used there. For the
latter in forest form one has a more useful comparison in absolute
group distance. Each nontree link, transported along the two trees
to the roots, is within $C(\log i)^C/\sqrt X$ of a product on a
bounded path of the preceding output. Indeed compare on the input
grid by filling a bounded loop between the two paths and use the
one-step comparison on the straight segments. This assertion is
read on the retained links and the parent margins. It is invariant
under simultaneous site changes, and holds also for the law (RK)
by joint variation.

Take two good histories agreeing on $x$. The tree links at each step
agree. Hence the maximum discrepancy in the inputs at the first
released level is at most $C(\log i)^C/\sqrt X$. At every subsequent
released level it is at most this plus a fixed multiple of the maximum
discrepancy at the preceding level, by the bounded product just used.
Thus every good completion of $x$ differs from any one good completion
by at most $C_1^p(\log i)^C/\sqrt X$ per link. Decrease $c_0$ so
that $C_1^p\le i^{\eta/4}$. This step uses common real trees, not an
assertion about arbitrary gauge choices on two draws.

Fix a good completion and take a common gauge of that completion, kept
fixed in the following integration. In those coordinates use the
product $B$ of Lie algebra balls of radius $i^\eta/\sqrt X$ at the
identity on the released nontree links. Include the exponential-coordinate
Jacobian in the potential. All good completions lie inside these balls.
By Markov applied to the original exceptional probability, the conditional
mass outside $B$ is negligible outside negligible $x$. In particular
the normaliser of this restriction at the initial $x$ is controlled.
All fields of $B$, whether individually typical or not, fit the inner
parameter charts, since passing from the common frame to any of the
local trees costs only a logarithmic power in path length. This remains
true at $x(t)$ of (PH) for $|t|\le\ell^b/\sqrt{nM}$ by increasing the
fixed lower power on $S/g$. Use the **same** product $B$ throughout
the motion.

*Gap throughout the product.* In the flat conditional at a single step,
write $a_j$ in this paragraph for a link variation, zero on the retained
links. The tree links are fixed so there are no free gauge directions
from that step. The retained-input marginal precision in the forest
coordinates at fixed output is bounded below by $cX$; the covariance
is a principal restriction of the inverse in
[IV 2825--2836](../../../Continuum%20Limit%20Manuscripts/INFINITE_VOLUME.tex#L2825).
The linear conditional mean map $P_j$ from the preceding output has
second-norm operator bound at most $C$ by the same row and column
bounds for the inverse times the mixed matrix, followed by restriction
to the retained part of the history. Thus `lem-increment-sum` bounds
the sum of flat conditional terms from below by
$$
      c X\sum_{j=j_0+1}^{j_0+p}
                    \|a_j-P_j a_{j-1}\|^2,\qquad a_{j_0}=0 .
$$
Here the input is the whole portion in the retained graph, with zeros
on the links fixed in this further integration. At the next step the
output is read in raw coordinates; the change from the preceding forest
coordinates has bounded norm at fixed trees. The first following
level, if present, contributes another nonnegative square even though
its input is fixed. It cannot simply be omitted from the nonlinear
action. Iteration and Cauchy-Schwarz give a lower bound
$c X C_2^{-p}\sum_j\|a_j\|^2$ after increasing $C_2>1$.
This is an estimate for the triangular map of **levels**. It is not
a product of bounds over the blocks within a level.

By (LS) and the common-frame comparison following (NS), the Hessian
error on this product, including the next level and the Haar term,
has row sums at most $C(\log i)^C i^{3\eta}\sqrt X$.
Indeed the zero-chart linear maps of the local output gauge add a
simultaneous gradient in the input and output, which cancels in the
flat conditional square, and the second derivatives of those coordinate
changes multiply first derivatives of size at most
$C(\log i)^C i^{2\eta}\sqrt X$ on the inner charts. When comparing a
local square with the full one, an omitted output gradient outside the
chart enters with the exponential tail already estimated for (RK).
Taking $C_2^p\le i^{\eta/4}$ and $4\eta<1/8$ makes the perturbation
smaller than half the gap. This supplies a uniform conditional lower
bound $cX i^{-\eta/4}$ on $B$ along the entire path. Disjoint intervals
are conditionally independent because successive factors read only
adjacent levels.

*The third connected moment.* Within an interval use the physical metric
divided by its largest mesh. Each interaction has logarithmic range in
these units. The number of variables within radius $d$ is at most
$i^{C_3}(1+d)^4$ because the mesh ratio within the interval is at most
$L^p$ at fixed lattice factor $L$. Both the upper Hessian row bound and
the inverse gap are bounded by fixed powers of $i$ independent of the
diameter of the square. For local functions $F,G$ one obtains
$$
  |\operatorname{Cov}_B(F,G)|
   \le i^{C_4}\exp(-i^{-C_4}\operatorname{dist}
        (\operatorname{supp}\nabla F,\operatorname{supp}\nabla G))
                 \|\nabla F\|_2\|\nabla G\|_2 .
$$
Indeed conjugate the differentiated Neumann equation of `p-convex`
by the diagonal exponential of distance from the first support.
The error in the Hessian after conjugation is bounded by its absolute
row and column bound times
$\exp(i^{-C_4}(\log i)^C)-1$, smaller than half the gap for $C_4$
large. The boundary term remains nonnegative because the domain is
a product of convex balls and the weight is scalar on each link.
One may integrate on the faces of the product by using the Neumann
form on each factor. The estimate is uniform in the fixed remaining
parameters of the path.

Let $s(t)$ denote the sum of the incident log potentials. Write $s'$
as a sum of local functions $f_\alpha$ and likewise for the second
and third derivatives. Each has polynomial supremum, and $f_\alpha$
and the second derivative terms have polynomial first derivatives in
the integrated variables by the third derivative estimate of (RK).
Only $M i^{C_5}$ terms vary. In the third centred moment for a triple,
choose the two most distant supports by their centres, at distance
$d$. One of the two has distance at least $d/2$ from the remaining
centre. Pair its centred factor by the covariance inequality with
the product of the other two centred factors. The gradient product
rule costs only a polynomial, hence the triple costs at most
$i^{C_6}e^{-i^{-C_6}d}$, allowing for the logarithmic diameters.
For a given first centre there are at most $i^{C_7}(1+d)^8$ choices
of the other two within distance $d$. The sum over distances costs
only another polynomial. The covariance with the second derivative
is estimated by the two-factor version. Terms from different
independent intervals have zero joint cumulant. With the exact
third derivative formula of `lem-vertical-cost` this yields
$$
       \left|\frac{d^3}{dt^3}
              \left(-\log\int_B e^{-s(t)}\right)\right|
                           \le M i^{C_8}.                         \tag{CC}
$$
In particular no factor counting the other patches remains for
each of the two extra insertions.

*Restoring the unrestricted conditional integral.* This part needs
only an exceptional-set estimate at the starting point. Let $S_0$
and $S_B$ be the negative log integrals over the full space and $B$,
respectively, with the same joint normalisation. Apply the displacement
proof of (FD) to the remaining variables of the retained law, including
the Jacobian of the prescribed motion. Its input is the event for the
joining records, which has not changed. At either endpoint of the move
$S_B(x(t))\ge S_0(x(t))$, while $S_B(x)-S_0(x)$ is negligible by the
conditional mass bound. Hence the two lower bounds on the cost of
the move hold for $S_B$ with only negligible loss. Taylor expand this
same restricted integral using (CC). At the starting point the mixed
Hessians of $S_B$ and $S_0$ differ negligibly: use the expectation
minus covariance formula for each with its own normaliser. The
derivatives of the **integrand's log** in that formula are bounded
by polynomials on the whole compact space by the construction of
(RK). A polynomial times the negligible conditional tail is still
negligible, including the polynomial count of coordinates. The
restriction $B$ was frozen when differentiating. This proves (PH)
after the stated integration without assuming any regularity probability
at the shifted data. $\square$

*Restriction on the number of steps.* This removes spatial strips,
not the retained levels at the ends of the intervals. If $p$ is a
large multiple of $\log i$, the crude $C_1^p$ and $C_2^p$ bounds may
exceed the chart and the available strength. The one-step argument
does not on its own give the same comparison conditioned on just the
finest data and the joining paths through all the levels of the graded
region.

<a id="lem-all-fine-levels"></a>**All finer levels with the crossing grid retained.**
On flat rectangular banks one can integrate the entire part of the
retained history from $k+1$ to $m$ with the grid $k$ fixed in the
integration. Here $a_k\asymp g$, $m-k=O(\log i)$ with any fixed
multiplicative constant, and the comparison is on the straight common
window at fixed period. Keep the $k$-grid joining paths, the finer data
on the observed spatial portions at $m$, and the coarser levels.
In an angular motion the joining paths are allowed to move.
The grid $k$ is the parameter of the fine integral, not a frozen value
of those paths during the motion.

For this statement use rectangular banks, with the inner and outer
planes of the opening parallel to the coordinate directions. Each bank
has depth and tangential sides much larger than $\lambda a_k$.
Use rectangular thickenings by $C\lambda a_j$ in the maximum norm,
with a large logarithmic power $\lambda$. Allow the two enlarged boxes
to merge when they overlap. Round with the fixed stencil margins of
(RK). The retained graphs include the paths below. At a lateral edge
use paths directed into the available rectangle. One may also keep
the fine links of a product time neighbourhood of the held portions
of depth at most a logarithmic power times $a_m$. Take $\lambda$ large
enough to include it. This statement does not require a rectangular
continuation of the held links across the gap.

The conclusion is (CC) for the fine integral, and hence (PH) for the
marginal on the retained coarser coordinates, for motions of the stated
size leaving the fine observations fixed. The polynomial power in (CC)
is independent of the number of fine **sites per crossing cell**, including
when $g/a_m$ is a large power of $i$. We use the enlarged-window version
of (RK) from `lem-connected-integration`. The following proof explains
both the gauge choice and the role of the spatial reconstruction.

*Site choice for integration.* Keep every vertex of the observed fine
links and of the fixed grid $k$ as an anchor, including any coarser
vertices. Use one common site change at all occurrences of a site. The
following trees are for the final integration, distinct from the
one-step forests defining (RK). On level $j>k$, every new vertex not
an anchor is attached to an anchor on the spatial row by a path of
length $O(\lambda)$ on that level. The internal vertices are new,
and the paths form a rooted forest. To see this, delete the older
vertices from the rectangular grid except for possible terminal
anchors. The deleted grid is a sublattice of spacing at least two.
Move a point to the occupied row over its bank along a coordinate
path of length $O(\lambda)$, moving into the rectangle first if
necessary. An encountered deleted vertex can be bypassed round a
unit square for a straight segment, or through the opposite corner
for a turn, using an inward transverse direction. The detour vertices
are not deleted since at least one coordinate is a unit displacement
from the sublattice. At the arrival end take an available row site,
or stop sooner at the first anchor. The boxes have room for these
detours. Use shortest distances to the anchor set in this graph,
choosing a parent that decreases distance by one. This gives the
required forest with one tree edge per free site. A vertex appearing
on several levels is assigned a tree edge only at its coarsest
occurrence. The coarser retained boxes have room for each repeated
vertex by the predecessor margins. The construction can be done
with inward rounding of full grid boxes and their incident tree
stencils by including a bounded extra layer of sites.

Set these tree links equal to one, using the site gauges fixing
the anchors. This is an exact Haar operation: integrate the site
frames by successively removing the leaves. It is valid for the
normalised block model as well. In (RK) the parents and preceding
coordinates were put in a common local output tree frame. A site
change leaves those coordinates unchanged up to the one simultaneous
root conjugation, and the regular completion by the identity, the
radial clips, Haar factors and all normalisers respect it. Unretained
frame variables of the original step are restored by Haar measure.
Thus every reverse kernel is equivariant. This argument does not
fix independent gauges on distinct levels. In particular no power
of a field-dependent determinant is lost by using the new trees.
In the linear problem the corresponding tree increments vanish.

*Lower bound for the complete conditional quadratic.* Use first
$Q_{\rm unit}$ from (NS) and complete any retained variation on the
whole stack. Set the retained variations at $k$ and on the observed
fine links to zero. Write $E=Q_{\rm unit}^{1/2}$ and allow fixed
logarithmic powers in constants. By the step inequalities in (CL)
the second norms of the curls on every finer level, and of the
differences from the next straight segment, are at most $(\log i)^C E$.
We also need the following consequence of the return part of (CL)
on **each** level $j\ge k$:
$$
     \|A_j\|_{2,\text{spatial edges within a held rectangle}}
                                 \le (\log i)^C E .               \tag{RA}
$$
Indeed start the return refinement at $j$ with an arbitrary unit
current on these edges and no normal crossing. The initial divergence
has bounded second norm. Use the common-shift refinement within the
rectangle down to $m$ and the final pairing is zero. For the boundary
split the current into a bounded number of parts by the side of the
midplane in each spatial direction, resolving straddling edges
consistently. Translate towards the interior using consecutive offsets
on that side of zero and the corresponding coordinate connectors.
The displacements of all descendants have total range $C a_j$ and
cannot reach the opposite edge. This gives (RA) by duality including
the faces of the opening. The same proof controls paths of logarithmic
length and bounded logarithmic congestion by Cauchy-Schwarz.

For each retained vertex $x$ on level $j$ let $b_{j,x}$ be the
integral to an anchor in its bank along a short path. At a new vertex
use the tree just fixed, so $b_{j,x}=0$. At an anchor on the observed
row take the empty path. For an anchor in an additional held time
layer use a short vertical path to the row: this costs at most a
logarithmic power times $E$ in second norm by the same return argument
if there is room for the shifts. Alternatively at its first such
occurrence refine the short path to the fine grid by straight segments.
The ratio of that level to the finest spacing is bounded by the
logarithmic thickness whenever the vertex is off the row. The final
path is held. The latter argument also handles a one-cell margin at
a time face.

At a repeated vertex choose any such path on the finer grid, of
length $O(\lambda)$, with its end on the same bank when possible.
The difference from $b_{j-1,x}$ can be estimated by replacing the
old path by straight subdivisions, joining the row endpoints and
filling the resulting loop. The replacement uses the step bound, the
row connector uses (RA), and the filling uses the curl bound. All
multiplicities are at most powers of $\lambda$: the fillings in the
full grid stay within $C\lambda$ steps, there is one path per vertex
and the scale ratio of a step is fixed. When the row endpoints are
on opposite banks, $g\le C\lambda a_{j-1}$. In this case join each
to a nearby level-$k$ row vertex on its own side using (RA) and use
a crossing in the fixed level $k$ as the rest of the connector.
This level has zero variation. Its replacement by straight
subdivisions through $j$ costs only a logarithmic power by the
step inequalities, since $a_k/a_j\le C\lambda$. The same convention
handles a repeated vertex already present on the fixed grid, whose
initial path may be taken in that grid.

Consequently the second norm of $b_{j,x}-b_{j-1,x}$ over repeated
sites is at most $(\log i)^C E$. A value is inherited by only the
**same vertex**, never by the full descendant block. Together with
the zero values at the other new sites this gives
$\|b_j\|_2\le(\log i)^C E$ by summation over the levels. For an edge
join its ends to their two row anchors and repeat exactly the loop
estimate just given. The second norm of the edge array less the
signed differences of $b_j$ is at most $(\log i)^C E$. It follows that
$$
           \sum_{j=k+1}^m\|A_j\|_{2,D_j}^2
                       \le (\log i)^C Q_{\rm unit}.               \tag{RF}
$$
No assumption on the completion was made, so take the infimum.
With (NS) this is a conditional gap $cX/(\log i)^C$ for the flat
part in this choice of coordinates. The comparison is in the
quotient at the linear level: a flat gauge change fixing the anchors
does not change the complete quadratic. One must allow a joint
representative on the nested sites when taking the infimum.

*A product containing the good conditional inputs.* A lower bound on
the linear form would be insufficient if the actual fibre were spread
over unrelated charts. Here the observed spatial reconstruction avoids
the second loss exponential in $m-k$. In this paragraph take the spatial
jump exponent so small that its powers and the high-moment slack in
`lem-nested-frames` cost less than $i^{\eta/4}$. One can use separate
auxiliary seeds for this argument, fixed as additional independent
conditioning variables. Work on the event of the individual step
comparisons, shrinking plaquette bounds and spatial reconstruction
bounds from the original history; all have negligible total failure
probability by the polynomial counts. All the required choices can
be made for the finitely many steps before any observation is fixed.
When passing to the retained law take the projection of this joint
good set and its image under the tree fixing. Thus a good retained
configuration need only admit a good completion. The proof below
uses the same observed data for the two completions and does not
need a chart selected by unobserved variables to be part of the
conditioning.

Compare two such configurations with the same remaining fields, the
fine data and seeds fixed, in the new tree coordinates. Choose small
frames for one completion as in `lem-nested-frames`. For the second
completion use exactly the same frames on the fixed grid $k$ in the
enclosing neighbourhood, then apply the refinement construction to
its finer links. This is possible because the $k$ links in that
neighbourhood are fixed and the successive margins contain the
corner stencils used in the interpolation. Denote the resulting
site changes by $G_x^1,G_x^2$, also incorporating the inverse of
any previous tree fixing on these completions.

For every anchored vertex on a held spatial portion there is a
transport to a $k$-site of the same portion, computed from the common
fine links and seeds, approximating the change of its two endpoint
frames in either history up to $i^{\eta/3}/\sqrt X$. Here are the
details at the edges. Start at this fine vertex and use a succession
of spatial jumps up to $k$. Before each jump travel in the current
grid to a new block centre with a fixed multiple of the next mesh
as bank clearance, moving into the rectangle first. These paths
have $O(B)$ steps for jump ratio $B$, and at the first scale one
may start directly with the recorded fine links. All later stencils
are in the rectangle. Use the same path and the same measured
minimising matrix at its new centre in both histories. For the last
centre on the $k$ grid use the measured basis there at the *same*
physical vertex: the comparison with a prescribed true frame needs
the following last alignment. The **product of the measured changes
at that vertex down to the initial uniform frame** approximates
$h_k$ there by the centre estimate in `lem-retained-join`. This
product is known. Thus the end comparison uses $G^1=G^2$ at that
vertex and no assumption that two hidden comparison gauges coincide.
At the start the initial uniform frame is known as well. Summing the
bounded number of path and centre errors in (WTG) yields the claimed
precision. The construction here uses the full-group spatial proxy
with the same initial uniforms on the held lifts. It is equivariant
under the site changes fixing those lifts. For known time layers,
use a logarithmic number of held fine links to reach the spatial
portion. All assertions are about the full held links in this
conditional comparison.

It follows that $G_x^1$ and $G_x^2$ differ by $O(i^{\eta/3}/\sqrt X)$
on the anchors. Every other site is connected to an anchor by a
path of logarithmic length in the new tree. Those tree links are
identical in the two configurations, and small in the respective
common frames. Telescoping the two products bounds the difference
of the frames at every site by $O(i^{\eta/2}/\sqrt X)$. Thus in
the *first* common frame every good completion has link logs of
that size. The product of balls of radius $i^\eta/\sqrt X$ in this
frame contains all good completions. This uses a path to an anchor
at the birth level, not an accumulation of errors over all fine
sites in a descendant block. The representative tree edges kept
fixed in this integral need not be the one-step forest edges in (RK).

*Conditional integration.* The product is frozen at the starting
configuration. The coordinates not released are fixed parameters,
including the tree values after the site change. In particular the
change of variables on the free coordinates uses fixed translations
and the exponential chart. The tree operation itself has Haar
Jacobian one. Apply the common-frame estimate of `lem-increment-sum`
with the enlarged Taylor radii to this product, including the
normalisation at every step. The chain estimate in the raw link
directions is legitimate because both the local quadratic square
and the regular kernel are invariant under simultaneous changes
at the nested sites. The flat linearisation of the transformation
to a forest coordinate involves paths of bounded length in one
step, never a substitution down the whole chain. The Hessian
error $C(\log i)^C i^{3\eta}\sqrt X$ is less than half the bound
from (RF) for the indicated small $\eta$. The same holds on the
short translated segment of (PH). The conditional mass outside
the product at its start is negligible off negligible remaining
data, by the two-completion argument and disintegration.

For the covariance estimate of (CC) use distance in units of $a_k$,
the **largest** spacing of this integration. Conjugation still costs
at most a logarithmic power times $X$ times the small weight exponent,
by summing interaction rows. There is no factor counting fine sites
in that operator norm. The scalar generator is diagonal in the link
index and the weight is constant on each link's ball. The weighted
Neumann estimate therefore holds with decay rate an inverse
logarithmic power in this distance. In the final triple sum only
factors differentiated in the remaining variables enter. For the
fine integral these belong to the first reverse factor, with input
at $k+1$ and output at $k$. In particular there are at most
$(\log i)^C(1+d)^4$ possible centres within distance $d$ of a
differentiated centre, independently of $m-k$. The same bound
applies to the gradients of these local factors in the integrated
variables. The argument for (CC) and the one-sided comparison
$S_B(x(t))\ge S_0(x(t))$ apply. This proves the claimed conclusion
for the marginal through the finest level. $\square$

*Scope of the elimination.* In this statement the fields at the
crossing grid, including its links other than the joining paths,
and the coarser layers are still present. The conditional gap (RF)
uses their zero variation. It is not yet an estimate for the
inverse with those fields also integrated out. The proof also
uses the rectangular held geometry and the indicated margins;
a varying observation prefix requires its own verification.

<a id="lem-pinned-crossing"></a>**Releasing the crossing grid while holding its joining transports.**
We give the argument for the smooth retained model with full rectangular
banks. This is a statement about the normalised replacement in integrated
variation, not about derivatives of the discarded measure.

Use an array with all sites of a square lattice of spacing $R$ in the
opening, $R/g\asymp i^\rho$, taking $\rho$ sufficiently small. Write
$X=X_m$, $N=(S/g)^2\asymp n M$ for a square of physical side $S$;
take the region of comparison of side comparable to $S$, with spatial
bank depths comparable to $S$. Take $S/g$ a sufficiently large fixed
power of $i$. Use the straight grids through level $m$ with $m-k=O(\log i)$.
Take the top mesh comparable to $S/\lambda$ and an enclosing retained box
of side $O(S)$ there. Use the nested boxes as in `lem-all-fine-levels`.
Leave room near the lateral faces for the stencils, or include the
corresponding boundary patches up to bounded changes of spacing.
For the estimates below impose the path condition on the whole part
of the opening being integrated. If a tangential buffer is included,
continue the array through the buffer. There must be no unpinned
opening of size comparable with $S$ in the integration region.
One can take the tangential section of the two rectangular banks
equal to the whole section of the opening and add $O(\lambda a_j)$
lateral margins at the respective levels. Use the measured paths
from `lem-retained-join`. Use the group lift with full held links
at the fine level. The measured frame matrices including $\widetilde U$
are fixed by this data once the initial seeds are held. The compact
angle can be kept in $G$, using adjoint logarithms only in the
concentration estimate.

We will use the following convention on powers. A factor $i^{O(\eta)}$
has a fixed constant in its exponent independent of the side exponent
of $S/g$ and the number of levels. Take $\eta$ sufficiently small
relative to the fixed powers from the top comparison below and to
$1/8$, then $\rho$ and the frame-comparison losses sufficiently small
relative to $\eta$. Fixed powers of $\log i$ can be absorbed by
arbitrarily small additional powers. The chart parameters of (WH) and
(WF) can be chosen with this smaller $\rho$, since it is the exponent
of $R/g$ and is taken small after the exponent in $g/a_i$.

*Tree gauge with no prescribed top values.* Use the forests with anchors
at the fine observed vertices as in `lem-all-fine-levels`, starting at
the top. On the top graph use paths to the held portions of length
$O(\lambda)$ without older vertices. Give each free vertex one parent
only at its coarsest occurrence. When there are two banks the construction
does not join two different anchors by tree edges. Each of the disjoint
joining paths has at least one remaining nontree edge, since its endpoints
are anchors. Replace one such edge per path by its group product, leaving
the other nontree edges as free coordinates. This preserves product Haar.
In the conditional integration the joining products are fixed. Fixing the
tree changes neither the held links nor those products.

The common chart argument for two good completions still works. Instead
of using the fixed top frame, use the measured bank comparison of
`lem-all-fine-levels` up to a common site on each of the two banks.
There is room to do so at mesh $S/\lambda$ by the depth assumption,
taking the last jumps to a common grid with a bounded number of paths
of logarithmic length there. Thus all the changes of the anchor frames
between two good completions are within $i^{\eta/3}/\sqrt X$ of one
constant on each side, in the common gauges. The constants can be
compared using one fixed joining product: the two products agree in
the original frames and each has bounded length and hence log of
size $(\log i)^C/\sqrt X$ in its own small frame. After one overall
rotation the differences of the anchor frames are small on both
sides. Propagate along the integration trees. Thus at fixed paths and
fine data every good completion belongs to the first small chart with
room, as before. The argument uses the *unprojected* joining products
when aligning $G$ frames.

*Linear estimate with path pins.* Use the same return estimate (RA),
but now use (CL) on the $k$ grid. With $E^2=Q_{\rm unit}$ on a complete
linear extension, first allow the additive joining sums $T_l$ to
be nonzero at the selected sites. By the one-site square estimate in
(PC), or by subtracting the means in the small squares,
$$
          \sum_p|\theta_p|^2
        \le n_* (\log i)^C\left(E^2+\sum_l|T_l|^2\right).
                                                               \tag{PF1}
$$
Here $n_*=(R/a_k)^2\asymp i^{2\rho}$ and the left side uses the
full tangential grid of `lem-crossing-lift`. Each small square contains
a selected site, with bounded overlap if the last square is rounded.
The estimate uses the difference bound in (CL) and the bound on the
sampled errors by the sum over all sites. It controls the constant mode
too, without a prior lower bound on its cost.

For $j\le k$ repeat the normal-current refinement from that level.
Use normal paths across the opening of length bounded in $j$ units,
with ends a fixed number of cells into the banks. They read averages
of the fine transports over tangential cells of side $a_j$. The
difference from the $k$-grid choice of endpoints is on the held row
and vanishes at the fine level. Use nested cells by choosing the
successive offset sets consistently. Jensen and (PF1) give the same
upper bound for the sum of squared path values at every such level.
One-sided nested offsets are allowed at the lateral boundary. More
explicitly, cover the tangential rectangle by a bounded number of
families of mesh columns, each with its averaging square directed
inwards. At an end choose the representative at the available edge
of that square. One may shift a coarse path to that representative
by a bounded number of steps, using (RA) and the intervening curl
rectangle; use bounded overlaps of the fine squares when rounding.
For links in the extra lateral margin one first joins to a nearby
representative in the rectangle by paths of length $O(\lambda)$,
using only anchor endpoints in the rectangle. These comparisons are
of full-grid cochains, before taking their minimum energy. At levels
$j>k$ a comparison across banks is needed only if $a_k/a_j\le C\lambda$;
in this case use straight subdivisions from $k$ as before.

Return to the edge and repeated-vertex argument of (RF), using these
path estimates in place of zero crossings. At the first level there
are no inherited vertices, and every unanchored vertex there has
a short tree path. The estimates add by the triangle inequality over
the $O(\log i)$ levels, with only the same site inheriting an old
value. This proves
$$
       \sum_j\|A_j\|_{2,D_j}^2
        \le n_* (\log i)^C \left(E^2+\sum_l |T_l|^2\right).        \tag{PF2}
$$
Here $D_j$ includes the incident forest edges and the prescribed
margins, with logarithmic changes of size permitted. In the linear
tangent to a fixed *group* product in the chart of radius
$i^{2\eta}/\sqrt X$, the sum $T_l$ is bounded by
$C i^{2\eta}X^{-1/2}$ times the sum of the norms of the path
increments, by the derivative of multiplication in logs. The paths
are disjoint of bounded length. The corresponding contribution can
be absorbed in (PF2), since $n_*i^{4\eta}(\log i)^C/X=o(1)$.
This proves the lower bound $X i^{-O(\eta)}$ for the reference
precision on the free tangent, by (NS). It applies also after
fixing further top variables, by restriction.


*Third derivatives on the central charts.* The estimate needed here
is stronger than the deterministic polynomial bound used for (CC).
For one reverse integral (RK) the third derivatives of its log in
the inner window are at most $X i^{O(\eta)}$ with only logarithmically
many arguments per site. To see this take the extended integral before
passing to the group. On scaling the integrated variables by $\sqrt X$
about their conditional minimum, the Hessian is between two fixed
positive constants and within $i^{O(\eta)}/\sqrt X$ of the constant
flat matrix by the remainder clip in (LS). The third derivative of the
integrand's potential in unscaled units is $O(X(\log i)^C)$ up to
$i^{O(\eta)}$: in differentiating the clip, inverse radii multiply
the first and second Taylor remainders of the corresponding orders.
The integrated dimension is at most $(\log i)^C$. On a ball of
sufficiently large logarithmic radius in the scaled variables
Taylor's formula compares the centred density with the flat normal
one to relative error $i^{O(\eta)}/\sqrt X$. The quadratic bounds
make the complement negligible for every fixed polynomial moment
by increasing the log radius. This includes the normalising integral.
For the statement about the centred density here the origin is the
minimum, not necessarily the mean.

In the exact third derivative formula preceding (CC), a first derivative
of the potential, less its value at the minimum, has a linear part
of size $O(\sqrt X(\log i)^C)$ in fixed moments and a remainder of
size $i^{O(\eta)}$. A second derivative less its value there costs
$O(\sqrt X i^{O(\eta)})$. The product of three linear parts has
zero centred moment in the normal comparison. Its remaining cost is
at most $X^{3/2} i^{O(\eta)}/\sqrt X$. All other terms are at most
$X i^{O(\eta)}$ too. This proves the claim for both integrals of (RK).
Haar terms and coordinate changes on logarithmic paths respect this
bound. The normalisation and the floor of the group kernel in its
inner window have negligible derivative errors through order three
by the same tail estimate. The cancellation in the centred third
moment is essential.

At the top use the joint comparison on a graph of logarithmic size.
The scaled-log error in `lem-angular-extension` may be taken small
through order three, with an inverse power $i^{-\nu}$ independent of
$\eta,\rho$. Here are details of that version. Take the fourth order
instead of third in the last-chord estimate of (WD); at this top
graph there is no angular pivot in the top marginal. The same
conditional exponential moment bounds the fourth log derivative
on a small ball about a good point by a fixed polynomial in the
comparison parameter. Use Taylor differences through order three
on that ball with the value comparison at the finitely many translated
arguments (or use the translated-moment estimate). The value exponent
can be fixed arbitrarily large first and the comparison power then
decreased, since the graph has only logarithmic size. Using the
mollified cutoff in `lem-angular-extension` with one more derivative
extends the error with the claimed three bounds. Restore the independent
top tree gauges. Outside the log chart use a smooth positive floor and
cut off at a fixed group distance, with negligible normal tail; use the
same construction as for (RK). This changes the joint history only in
negligible variation. The nonconstant correction in unscaled coordinates
therefore costs at most $X i^{-\nu}$ in the Hessian and
$X^{3/2}i^{-\nu}$ in the third derivative, reducing $\nu$ to absorb
logarithmic factors. The quadratic top law expressed in small raw-link
logs differs from its linear pullback by terms with third derivatives
$O(X(\log i)^C)$, by differentiating the tree products. One can omit
this top replacement if the top is kept fixed.

*Free extension at the sampled angles.* Use Euclidean log variables
$y$ for the free links in the fixed common frame, with one pivot
deleted on each joining path. The pivot log is determined smoothly
by the angular argument and the other path logs; these paths are
disjoint of bounded length. At fixed sampled angular values the
pivot products in this frame are small by the chart construction.
The site changes and the path substitutions have Haar Jacobian one.
Include the Jacobians for the remaining link logs. At all
$|y_e|\le C i^\eta/\sqrt X$ the conditional free Hessian on the
product is bounded below by $X i^{-O(\eta)}$. Indeed the preceding
bounds, (PF2), (RK) and (NS) give that assertion for the tangent
quadratic. The extra derivative of the pivot map multiplies a
log gradient of size $O(\sqrt X i^{O(\eta)})$ at the crossing
level, hence is absorbed. In this argument take the top graph
spatially separated in level index from the angular paths.

Extend the free potential at these angular values alone, retaining
its Taylor polynomial through order two at the origin and clipping
the remainder coordinatewise at radius $C i^\eta/\sqrt X$ with
fixed spare factors. One may increase the outer exponent in (RK)
by a fixed multiple of $\eta$ if necessary. Call the result $V(y)$.
The derivative bounds, bounded incidence in adjacent levels and
the block gap give everywhere
$$
     V''\ge \lambda_0\,1,\qquad
     \lambda_0=X i^{-O(\eta)},\qquad
 \|V'''[u]\|_{\rm HS}\le X^{3/2}i^{-\nu'}\|u\|_2                 \tag{PV}
$$
for fixed $\nu'>0$ after reducing $\eta$. For the last estimate sum
the squares of the rows of the third tensor contracted against $u$.
There are logarithmically many slots per argument, including the
top, uniformly in the volume. At the top the clipping error in the
Hessian is at most $X i^{-\nu+O(\eta)}$. Elsewhere it is at most
$\sqrt X i^{O(\eta)}$. The extension agrees with the true conditional
potential of the retained model on the inner product, up to a constant.
It gives that product overwhelming mass by the Poincaré normalisation
argument of `lem-layers`. Use nested products with the smaller one
still containing every good completion. Their cutoff gradient costs
a polynomial since the whole dimension is polynomial in $i$.
This comparison is made for fixed starting data only.


*Lifting a smooth angular variation.* Take a prescribed array as in
(PH) with values sampled from a smooth profile supported in the
interior of the square, with Lipschitz constant at most a logarithmic
power divided by $S$ and supremum bounded by a logarithmic power.
Use the same rule outside with zero velocity. The profile may be chosen
from the fine data. Its expression in the common frame at the endpoints
of the paths is, up to one constant rotation,
the stated profile plus a discrepancy bounded by $i^{O(\eta)}/\sqrt X$
by (WTG) and `lem-retained-join`. Here use the common frame of a
single good completion chosen from the conditioning data. The root
changes are measured down to the initial frames. The endpoints are
fixed anchors, and the assigned joining products are fixed, so this
estimate is needed at just that one completion.

There is a lift to all free links with small mixed energy cost. The
following deliberately allows a power of $S/g$ instead of claiming
a scale-independent bound. In physical coordinates choose a smooth
scalar $\phi(x)$ of the spatial normal, zero on the inner bank and
one on the outer, changing only in the middle half of the opening.
On each grid assign to a link the increment of $\phi$ times the
profile at its starting position. Use a time cutoff to zero past
$C S$, one near zero, and a lateral cutoff if needed, with the same
Lipschitz bound for the multiplier. Use this construction on complete
grids, not just on retained links. In particular on the fine row it
vanishes on held links. At the top one may set the lift to zero,
paying only logarithmic cost since that mesh is comparable with
$S/\lambda$. On a selected path the additive sum is exactly the
profile: the tangential position is unchanged along the normal path.

At spacing $a$, the link size is at most a logarithmic power times
$\min(1,a/g)$. For a constant multiplier this field is a gradient
and the step carries it to the next gradient by the endpoint rule.
For the varying multiplier the curl and the noise residual in a
step each gain a further factor $O((a/S)(\log i)^C)$, by subtraction
at the output location. For the noise residual use the exponential
first moments of the linearised forward rows. The same estimate in
second norm follows for the tails by summing at each input link
before the output sum. There are $O((S/a)^3(1+g/a))$ possible
nonzero input links on the full grid. The squared cost is therefore
at most $(\log i)^C S/g$ per level. In the retained region there
are only $N(\log i)^C$ nonzero entries over all the levels:
at spacings $a\ll g/\lambda$ the support lies outside the retained
region, and otherwise the retained time depth is $O(\lambda a)$.
Coordinates at the top also obey this count.

Apply an additive gauge change to set the tree entries of this
lift to zero. Assign its scalar by the sum along the tree to the
anchor. The lengths and congestion within a birth level are bounded
by logarithmic powers, and a site is reused at most $O(\log i)$
times. Thus the same support and supremum bounds with changed log
powers hold, and the full quadratic is unchanged. This also preserves
the sums on the selected paths. Use the resulting free log components
as a constant vector $u$ in the chosen chart. Along the curve use
the measured right translation on the path and the increment $tu$
on the other coordinates. The pivot log derivative differs from the
additive lift by $O(i^{O(\eta)}/\sqrt X)$ on each path, by the
endpoint comparison above and bounded path length. This last fact
uses right translation of the measured group element, **not** a
straight displacement of its log relative to the estimator. The
latter could cost $O(1/\sqrt n)$ per path. The squared correction
cost in $Q_{\rm unit}$ is at most $C i^{O(\eta)}N/X$ since the
full form has bounded row sums in adjacent mesh units.

Let $F(y)$ now denote the first derivative of the joint potential
in this lifted direction, at zero angular displacement. On the
product we obtain
$$
 \begin{split}
 \|\nabla_y F\|_2&\le i^{O(\eta)}
                \big(X N^{1/4}+\sqrt{X N}\big),\\
 \|\nabla_y^2 F\|_{\rm op}&\le X i^{O(\eta)},\qquad
 \|\nabla_y^2 F\|_{\rm HS}\le X i^{O(\eta)}\sqrt N .                \tag{PF3}
 \end{split}
$$
For the first line use Cauchy-Schwarz in the flat quadratic with
the lift just constructed and the upper bound on a unit free input.
For the error use the small Hessian error times $\|u\|_2+O(\sqrt N)
\le i^{O(\eta)}\sqrt N$. Only the reverse factors need this error
bound since the lift was set to zero at the top. A top vertex which
is reused in a finer grid still has zero gauge increment at the
top. Derivatives of the pivot change contribute a bounded number
of log gradients per path. The second line follows by the local
third derivative bound for the reverse kernels and the support
count. In particular no power of the number of all the fine mesh
points enters (PF3).

Extend $F$ by keeping its affine Taylor polynomial and clipping its
remainder in the same product construction. The bounds persist
with fixed changes of the multiples of $\eta$. Indeed the change of
each active first derivative from its value at zero is at most
$X i^{O(\eta)}$ times the clip radius by the row bound. Thus the
second derivative of the clip costs at most another $X i^{O(\eta)}$
per active row. On the full extended space use $N\ge X^2$, so
the first line is at most $i^{O(\eta)}\sqrt{XN}$.


*The vertical equation.* Put $\mathscr L=-\Delta+\nabla V\cdot\nabla$.
Solve
$$
       \mathscr L f=-F+\mathbb E_V F,\qquad b=\nabla f .
$$
The expected square of $F+\nabla V\cdot b-\operatorname{div} b$
about its mean is then zero for the extension. We need uniform
derivative estimates for this particular choice, not just existence
of a minimiser. Differentiate once and twice:
$$
 \begin{split}
  (\mathscr L+V'')b&=-\nabla F,\\
  \mathscr L B+V'' B+B V''&=-\nabla^2 F-V'''[b],
                            \qquad B=\nabla b .
 \end{split}
$$
The inverse in the first equation costs $\lambda_0^{-1}$ in supremum
Euclidean norm and in the second at most $(2\lambda_0)^{-1}$ in both
supremum operator and Hilbert-Schmidt norms. Indeed along the diffusion
generated by $-\mathscr L$ transport by the fundamental matrices
of $\dot U=-V'' U$. Their norm is at most $e^{-\lambda_0 t}$.
For the matrix equation use transport on both sides of the source.
Integration in $t$ gives the claimed estimates; the same formulas
follow by differentiating the scalar semigroup integral. At each finite
cutoff the extended potential is uniformly convex with bounded higher
derivatives, and the source has bounded first and second derivatives
and at most linear growth, justifying the differentiated integrals by
these exponential bounds. Hence
$$
 \begin{split}
 \|b\|_\infty&\le i^{O(\eta)}\sqrt{N/X},\\
 \sup\|B\|_{\rm op}&\le i^{O(\eta)}(1+i^{-\nu'}\sqrt N),\\
 \sup\|B\|_{\rm HS}&\le i^{O(\eta)}\sqrt N .                       \tag{PF4}
 \end{split}
$$
For the operator estimate use (PV) also as an operator bound. In
particular the operator estimate is strictly smaller than $\sqrt N$
by a power. A Hilbert-Schmidt bound alone would not give this.

*Change of variables at a sample.* On the good fibre in the original
retained model move the angles by right translation as prescribed,
and in the free chart move $y$ to $y+t(u+b(y))$. Use
$t=\pm(\log i)^{b_0}/\sqrt N$ as in (PH), with $b_0$ large fixed.
Take $\eta$ small compared with $\nu'$ and then take the lower power
in $S/g$ large. By (PF4), $|t|\,\|B\|_{\rm op}<1/2$ and
$$
  |t|^3\|B\|_{\rm op}\|B\|_{\rm HS}^2=o(1).
$$
Thus the free change is injective and the error in expanding its log
Jacobian through order two is $o(1)$, by the matrix log series.
Its displacement per coordinate is at most
$i^{O(\eta)}(\log i)^{b_0}/\sqrt X$. Use nested radii as follows.
The good configurations lie within $i^{\eta_1}/\sqrt X$ for arbitrarily
small fixed $\eta_1$ by decreasing the spatial proxy exponent and $\rho$.
In (PF3) and (PF4) the powers governing the displacement must not be
iterated through the radius of the extension. We give the required
refinement next.

*Two radii.* Construct the retained model with a fixed larger exponent
$\delta$ in place of $\eta$ in the radii of (RK), still small compared
with $1/8$ and the top exponent. In evaluating its first three derivatives
on the inner parameter window of size $i^{2\eta}/\sqrt X$, repeat the
single-block calculation with a second integration cutoff
$i^{4\eta}/\sqrt X$ in the Euclidean integration variables. Indeed
their conditional minimum lies inside $i^{3\eta}/\sqrt X$ by the
dimension bound on the local problem, and the uniform convexity of
the larger extension controls the remaining tail, including all the
polynomial derivative factors. On the smaller integration product
the two extensions of the integrand coincide, including derivatives
in the parameters. The block output density normaliser and the
positive floor also agree up to negligible derivatives there.
Consequently (PV), (PF3) and (PF4) on the inner extension use
$O(\eta)$ losses independent of $\delta$. Choose $\delta$ sufficiently
small first, then $\eta$ so that all these fixed multiples of $\eta$
are much smaller than $\delta,\nu'$, and $\eta_1$ smaller still.
For the actual Taylor expansion along the displaced links only the
third derivative bound on the **larger** window is needed. This avoids
assuming that the transport stays in the cutoff used to solve the
vertical equation.

On the starting good set the new point lies inside the link charts
of the retained model. In the common coordinates let $S$ denote the
joint negative log density including the log Haar factors for $y$.
Only the $y$ variables are written in these logs; the angular measure
is Haar. The remainder in expanding $S$ along the motion through
second order is $o(1)$. More explicitly, on the reverse factors
it is bounded by
$$
 C |t|^3 X i^{O(\delta)}
       \left(N(\log i)^C+\|b\|_2^3\right)
 \le (\log i)^C i^{O(\delta)+O(\eta)}
                 (X/\sqrt N+X^{-1/2}).
$$
Use the sum of cubes of the velocities for the bounded-incidence
tensors and $\sum|b_e|^3\le\|b\|_2^3$. The bounded-length pivot
substitutions preserve this bound. At the top the affine lift is
zero. Its extra cost is at most
$C|t|^3 X^{3/2}i^{-\nu+O(\delta)}\|b\|_2^3=o(1)$, decreasing
$\delta$ and $\eta$ first. The estimates have no factor counting
all triples of angular sites.

The common frame and $b$ can be selected at the starting angular
value, before drawing the free variables. In using a good completion
for this choice, take a measurable selection on the good fibres;
one may use compact inner good sets with negligible additional
probability loss at each finite cutoff. The outer action on the
angles is a fixed right translation given the fine data. Thus for
each angle the inner change is an injective map from a subset of
its fibre into the translated fibre. In the target use the same
site change as at the source for describing this image. Since the
held frames and tree values remain fixed, the Jacobian is exactly
the free log-coordinate determinant already estimated, with Haar
factors included in $S$. Equivalently perform the inner change first
under the angular integral, and then translate Haar. No differentiation
of the measurable chart selection in the angular variable is legitimate
or necessary.

The two opposite displacements are disjoint from the good event by
the argument of (FD). The same change-of-density bound therefore
gives, outside negligible joint mass,
$$
   S''_{(v,u+b)}+\operatorname{tr}((\nabla b)^2)
                 \ge {N\over(\log i)^{2b_0}} .                   \tag{PF5}
$$
The notation on the left is the second derivative along the prescribed
angular geodesic and the straight increments of the free logs, with
the velocities evaluated at the starting point. Fixed factors
relating $N$ to $nM$ can be absorbed in the choice of $b_0$.

*Integrating at the starting point.* Write $S'_0$ and $S''_0$ for
the first two derivatives of $S$ when the angular curve is taken
together with the **constant** free lift $u$. On the good product
$S'_0=F$. Under the extended free law the following identity holds:
$$
 \mathbb E_V\big[2\,dF\,b+V''[b,b]
                   +\operatorname{tr}((\nabla b)^2)\big]
                           =-\operatorname{Var}_V F .              \tag{PF6}
$$
Indeed $\mathscr L f=-F+\mathbb E_V F$ gives the first contribution
$-2\operatorname{Var}_V F$ by integration by parts, and the
differentiated equation or the integrated Bochner identity gives
$\operatorname{Var}_V F$ for the remaining two. This is the term
which would be lost by minimising a numerical Hessian at the sample.

To use (PF6) for the marginal, integrate (PF5) on the starting good
set conditionally on the angular data, and discard an additional
negligible set of these data by Markov. On the good product the terms
other than $S''_0$ agree with the integrand of (PF6). Their complements
are negligible in the integrated identity by the conditional comparison
of the extension, its moment bounds and (PF4). For the marginal
derivatives one may use the constant lift near the starting product
and continue it with a smooth cutoff to zero inside the free log
chart, extending by zero on the remaining free group coordinates.
Use that change of variables in the free integral. Its log Jacobian
derivatives vanish on the inner product, and their costs on the
transition are polynomial. The compact kernel derivatives elsewhere
are polynomial as well. Thus the marginal second derivative is
$\mathbb E S''_0-\operatorname{Var}S'_0$ up to negligible error, with
the expectations restricted to the good chart; the variance agrees
with $\operatorname{Var}_V F$ to the same accuracy. This proves
$$
     \partial_v^2 S^0_{\rm loc}(h)\ge
              {cN\over(\log i)^{2b_0}} .                          \tag{PF7}
$$
Here $S^0_{\rm loc}$ is the negative log density of the **entire
joining array**, with the fine observations fixed and all other
variables of the local retained model integrated. The top may also
be integrated using its specified replacement. The assertion holds
at a sample off negligible probability for a prescribed smooth profile
as above, or a polynomial list, including profiles determined by the
fine observations. It is invariant under a change of the common root.

<a id="lem-pf-transfer"></a>**Transfer of (PF7) to the Wilson marginal.**
In this particular comparison one can also return to derivatives of the
true normalised law. This needs a second input; variation alone would
not suffice. Write $p$ and $\widetilde p$ for the conditional densities
of all the full joining products given the fine data and seeds, relative
to product Haar, in the original and the replacement law respectively.
Then at the sample
$$
 \|\operatorname{Hess}\log p-\operatorname{Hess}\log\widetilde p\|
                        \le C_q i^{-q}                            \tag{PF8}
$$
to each fixed polynomial accuracy, outside negligible probability.

Indeed the joint variation of the data and products is negligible,
including the top replacement. Reset the base measure for
$\widetilde p$ to the original fine-data law at most doubling that
error. For $p$, conditioning on the entire history finer than $k$
leaves the last independent chords at $k$. All measured frame
changes are determined by the fine data, and each product has its own
pivot. A unit directional derivative through order three of the
conditional log density costs a polynomial in $i$ by the chord formula,
also after integrating other path variables and the finer history.
Specifically differentiate the density before taking its log, divide
by its positive integral and use the conditional expectation of the
derivative ratios. At this step a crude polynomial in the **whole**
array size suffices. For $\widetilde p$ the same assertion follows
from the global smooth local kernels and their floors, before any
conditional restriction to a chart. These derivative estimates are
deterministic and are needed in the compact variables only. The
power may depend on the region exponent, fixed before this transfer.

At an original sample the probability that
$|\log(p/\widetilde p)|>i^{-P}$ is negligible for every fixed $P$
by variation. The same is true at translations by $\pm i^{-D}$ in
each unit direction used for polarisation, with $D$ larger than the
first derivative power. Indeed Haar measure is unchanged and the
original density varies by a factor at most two there. Take symmetric
differences of the log ratio, choosing $D$ larger also than the third
derivative power plus the desired accuracy and the dimension loss,
then $P>2D$ with the same spare powers. There are only polynomially
many coordinate directions and normalised pairwise sums. The Taylor
remainders and polarisation give (PF8) in operator norm. The very
small step here differentiates the **difference** between two
densities, not the displacement bound (FD).

Transfer the exceptional event of (PF7) by joint variation and use
(PF8). Thus the true conditional marginal, with the **full** joining
products as arguments, satisfies
$$
          -\partial_v^2\log p(h)
                  \ge c N/(\log i)^{2b_0}                         \tag{PF9}
$$
for the indicated prescribed profiles, off negligible joint mass.
At fixed fine data the corresponding probability statement holds
off negligible data by Markov, with the powers chosen in order.
The chord proof uses no asserted independence after holding a
coarser field, and would not apply as stated with additional
downstream observations.

For a fixed-dimensional family of smooth profiles with a uniform
bound on the profile norms after normalising, the exceptional set
can be taken common to the family. Use a net at inverse polynomial
spacing on its unit sphere. The polynomial upper bound on the
actual Hessian just proved pays for the spacing, and the number of
points is polynomial for fixed dimension. In particular the same
lower bound applies to a direction chosen after seeing the sample
within such a family. This argument gives no net of polynomial
cardinality for the full growing angular space.

*Remaining distinction.* The square used above is macroscopic compared
with $\sqrt X g$ and has a regular array of observed-side patches.
The lower bound does not give the full Hessian comparison of
`est-graded`: one needs spatially local control on all relevant
frequencies, including motions selected from the field being integrated,
and estimates with the additional endpoint variables retained for the
ring comparison. In particular neither an exceptional set depending
on the profile nor a variation approximation to a marginal may simply
be inserted in the uniform hypotheses of `lem-density`.

<a id="lem-return-hessian"></a>**The angular Hessian above the length scale of the pins.**
Here is a simultaneous estimate, including the subtraction for the
normalised integral. Use the rectangular geometry, short trees, path
pivots and smooth retained law of `lem-pinned-crossing`. Take the
anchors on the two spatial rectangles, also allowing held rectangular
time layers of logarithmic thickness in finest units. Keep all path
products and optionally any prescribed subset of the other nontree
coordinates. Denote the latter list by $D$. The choice is in the
fixed tree gauge before selecting a completion. Always exclude the
pivots from $D$. Let $S_D^0$ be the negative log conditional density
of the path products given the fine observations, seeds and $D$,
relative to product Haar.

At a good starting sample use the small frame of (PF2). Write $v$
for the right angular velocities expressed at the path ends in this
frame. This is an orthogonal change per site from the prescribed
right velocities in the measured coordinates. Let $Q$ be the sum of
the flat local quadratics with their strengths, including the top,
as in (NS). For each $v$ write
$$
  K_D[v]=\min\{Q[A]: T_l(A)=v_l,\quad
              A=0\text{ on trees, held links and }D\}.
$$
Here $T_l$ is the additive path sum, and $A$ on the retained graphs
is in ordinary linear link coordinates. In (NS) the complete-grid
minimum is understood. With probability $1-O_q(i^{-q})$ for every
fixed $q$, simultaneously for **all** angular velocities,
$$
 \left|{\rm Hess}\,S_D^0[v,v]-K_D[v]\right|
        \le i^{-c} K_D[v]+i^\epsilon \sum_l|v_l|^2 .               \tag{RH}
$$
For any sufficiently small fixed $\epsilon>0$ take the chart losses
and $\rho$ sufficiently small afterwards. The positive $c$ may depend
on $\epsilon$. The list $D$ may range over polynomially many prescribed
choices. When $D$ is empty the same estimate holds at a sample of
the original Wilson marginal by (PF8). For general $D$ the comparison
with the original joint law here is in integrated variation only.

*The cancellation in a local factor.* Put $E^2$ equal to the infimum
of $Q_{\rm unit}$ for a retained variation $A$, and $L_*$ equal to
a sufficiently large fixed power of $1+\log i$, which may increase
in the proof. Use a complete extension of minimum energy. By (NS),
$E^2\asymp Q[A]/X$. In an adjacent-level neighbourhood of a reverse
factor, include the paths used to compute its gauged logs, allowing
$L_*$ mesh steps. The top counts as one neighbourhood. In each such
neighbourhood $P$ there is a Lie vector $u_P$ such that
$$
  A_e=(s_{e_+}-s_{e_-})u_P+r_{P,e},\qquad
  \sum_P\sum_{e\in P}|r_{P,e}|^2\le L_* E^2 .                      \tag{RH1}
$$
Here $s_x=0,1$ is the bank of the terminal anchor of the integration
tree of $x$, the same at all its occurrences.

To prove this, first take paths of logarithmic length in a common
neighbourhood whose ends have the **same** label. Their integrals
have squared sum at most $L_* E^2$ for logarithmically many choices
per neighbourhood. It suffices to use the finer of the two grids,
replacing the other edges by straight segments by (CL). Closed
paths are covered by elementary fillings in the complete grid.
For different ends $x,y$ of a path of mesh $a$, at least one of their
birth meshes is at most $C L_*a$. Otherwise both would be on a
single older sublattice with spacing greater than their separation.
The nearer birth gives a point on the specified bank within $L_*a$
of both ends, by its short tree. A vertex which is itself an anchor
has a path of length zero.

For each end, start at its birth and take its path to that bank.
At each successive finer mesh down to $a$ take a short path to
the **same** bank, with endpoint on the spatial rectangle. Such paths
exist by the preceding distance bound and inward rounding, including
when the start of the first path is on a lateral margin. If the birth
path ends off the row in the held time layer, append a time return
as in (RF), costing at most $L_*E$ in second norm. At each transition
compare the old path after subdivision with the new one. Connect
the two arrivals within the rectangle using (RA), and fill the
loop. Thus the change costs only the straight-step discrepancy,
the curl and the bank return of (RA). At the last mesh close the
specified path by the two returns in exactly the same way.
Birth trees have zero increment. For the multiplicities, at a
transition of mesh $a'$ each end being followed is itself an
$a'$-site, and only $L_*$ such sites lie within the filling distance
of any edge. At the final mesh there are only $L_*$ factors and
paths using that particular end. Sum over the logarithmically many
initial and final levels. This proves the same-label assertion
without replicating a coarse path over all its descendants.

Connect the vertices used by the factor by short paths in its full
neighbourhood. These auxiliary paths can use omitted edges of the
complete extension. Choose one representative per label present,
and for $u_P$ use the integral from the representative of 0 to the
representative of 1, or zero if only one label occurs. Subtract the
two paths to representatives and a closed path from each edge.
The assertion just proved gives (RH1). In particular
$$
 \sum_P\sum_{e,f\in P}|[A_e,A_f]|\le L_* E\|A\|_2 .               \tag{RH2}
$$
Indeed project the two entries onto the line through $u_P$.
Their projected bracket vanishes and the distance to the line is
bounded by the remainder in (RH1). Use bounded logarithmic incidence
for the retained entries. This argument does not require different
patches to choose the same colour.

*Second derivatives before integration.* In the small link logs let
$S$ denote the joint potential with the same measure convention as
in (PF5). First use straight increments $A$ in all nontree logs,
before the pivot substitution. In each factor the tree and forest
changes use logarithms of closed products. Call this map $C_P$
and its flat linearisation $C'_P(0)$. On the inner product of (PV)
its derivative differs from the linearisation by at most
$i^{O(\eta)}/\sqrt X$ in block norm. Also
$$
 \sum_P\|C'_P(0)A\|^2\le L_*E^2,\qquad
 \sum_P\|C''_P[A,A]\|
 \le i^{O(\eta)}( E\|A\|_2+X^{-1/2}\|A\|_2^2 ).
$$
For the first inequality use straight subdivision and the closed
path fillings above. For the second, the second differential at
zero of a log product along straight log velocities is a sum of
brackets of its signed entries, by multiplication through degree
two. Apply (RH2). Moving from zero to the product costs the chart
radius times the third derivative bound for the log **product map**,
which is polynomial in path length by the ordinary product rule.
All paths remain in the fixed identity chart. Haar factors in free
log coordinates have bounded diagonal second derivatives.

Inside the gauged coordinates the gradient of a factor costs
$\sqrt X i^{O(\eta)}$ and its Hessian differs from the flat block
by $X i^{-c_0}$ for some fixed $c_0>0$, by (RK) and the top estimate
preceding (PV). For the reverse factors use the zero gradient at
identity and the two-radius argument of (PF4). The top error is
applied to the **cycle** differential. Thus by the chain rule
$$
 |S''[A,A]-Q[A]|
 \le i^{-c_1} X E^2+
        i^{O(\eta)}(\sqrt X E\|A\|_2+\|A\|_2^2) .                 \tag{RH3}
$$
Here and below the flat block uses the linearised products. A
bound for the error of order $\sqrt X\|A\|_2^2$ would give a
strictly smaller frequency range.

We detail two points about the pivots. Use the angular geodesics
and move the nonpivot free logs by the remaining entries of $A$.
At the starting angle the induced pivot velocity differs from
$A$ there by at most $i^{O(\eta)}/\sqrt X$ times the norm of $A$
on its path. Its acceleration at the identity is again a sum of
brackets on that path, since $v_l=T_l(A)$ and the pivot is a
product of the inverse partial paths and the translated product.
Away from identity the error is bounded by the chart radius times
the squared path norm up to logarithmic factors. The proof of
(RH1) includes these bounded paths as additional neighbourhoods.
Thus the acceleration times the gradient is covered by (RH3).
For the velocity correction use Cauchy-Schwarz in $Q$ and the upper
bound $Q[B]\le L_* X\|B\|_2^2$ from the local blocks. Applying
(RH3) to the corrected velocity therefore gives (RH3) also along
the lifted angular curve. The fixed right velocities here are in
the frame of the path **end**, so that varying a free log does not
vary this identification. The Haar substitution of a pivot has no
density factor.

*The integrated term.* Use the minimiser $A=A(v)$ defining $K_D$,
which exists since the pivots realise all increments, and is unique
by (PF2) on the zero-sum subspace. With this constant lift let $F$
be the first derivative along the curve. For a unit vector $w$ of
free log increments let $B$ be its linear lift with path sums zero.
Then $\|B\|\le C$ by the disjoint bounded paths. The mixed flat
term $Q(A,B)$ vanishes by stationarity. On the inner product,
$$
 \|\nabla_y F\|\le
     i^{O(\eta)}\sqrt X\|A\|_2 + X i^{-c_2} E .                    \tag{RH4}
$$
Indeed for a reverse factor the ordinary log Hessian row error is
$\sqrt X i^{O(\eta)}$ by the comparison following (NS). For the
top error use $\|C'_{\rm top}(0)A\|\le L_* E$ as in (RH3), with
$\|C'_{\rm top}(0)B\|\le L_*$. The second derivatives of product
maps now cost at most $L_*\|A\|\|B\|$ after summation, and multiply
only gradients. Both pivot velocity corrections cost at most
$i^{O(\eta)}\sqrt X\|A\|$ after multiplication by the Hessian.
This proves (RH4) by duality.

Condition on the fixed data, $D$ and the starting angles. On each
good fibre the free extension in (PV) works with the further
coordinates frozen. The free Hessian lower bound restricts to the
smaller tangent space and the product containing all good completions
is unchanged. The same normalisation argument with an inner cutoff
applies by Markov on the enlarged data. Use a cutoff for $F$ equal
to one on the smaller product, supported in the inner window where
(RH4) holds. Its derivative cost is polynomial on a set of negligible
conditional probability for the extension. For $\|v\|_2=1$ the lift
has polynomial norm by using the pivot-only competitor and (PF2).
Hence Poincaré with (PV), followed by transfer on this product, gives
$$
 \operatorname{Var}(F\mid h,D,\mathcal F)
   \le i^{O(\eta)}\|A\|_2^2 + X i^{-c_3}E^2+O_q(i^{-q}) .          \tag{RH5}
$$
Use the local lift continued by a cutoff as after (PF6) in taking
the two derivatives of the marginal. The Jacobian is constant on
the inner product and all terms off it have polynomial bounds.
The exceptional set used here concerns solely the conditional mass
of the complement of this product. All polynomial bounds on it are
uniform on the unit sphere, so there is no net or direction-dependent
exception in (RH5).

The marginal Hessian is the mean of the second derivative in (RH3)
less this variance. Apply Young's inequality to the mixed term with
a loss $i^{\epsilon/4}$ on the squared link norm. Now use
$\|A\|_2^2\le i^{2\rho}L_*(E^2+\|v\|_2^2)$ by (PF2), and
$X\gtrsim i^{1/4}$. Taking the small exponents in the stated order
proves (RH). The passage by (PF8) for $D$ empty preserves the
simultaneous bound by operator norm. One may transfer the existence
of a compatible starting frame together with the inequality by
projecting the good joint set to the common data and products.

*Range.* By (CL), on the full $k$ grid the sum of squared neighbour
differences of the path values is at most $L_*E^2$. For the selected
grid the same bound holds with another logarithmic power, by the
point-to-mean bound in (PC) on pairs of adjacent squares and bounded
overlap. Therefore $K_D[v]\ge X L_*^{-1}\sum|\nabla_B v|^2$.
In particular for
$$
      \sum|\nabla_B v|^2\ge i^{2\epsilon}X^{-1}\sum|v_l|^2
$$
the marginal Hessian is $(1+o(1))K_D[v]$ simultaneously. This is
an estimate on the whole specified cone of directions. It is
in the starting frame and does not require invariance of a Fourier
subspace under changes of frame. The loss in (RH) still permits a
negative term on slowly varying rotations. In particular (RH) cannot
be added to (PF9) to conclude uniform positivity on the intervening
scales.

<a id="lem-angular-subspace"></a>**Selecting slow directions by the Hessian inside the integral.**
We give a simultaneous lower bound on growing spectral subspaces.
Use the same setting as (RH), including the option of retaining $D$.
Express the path velocities first in the common **observed** axes
of (WT), with the prescribed frame changes frozen. Write $K_*$ for
the numerical flat minimum $K_D$ treating these axes as coincident,
i.e. using the same real matrix on the site index tensored with the
identity in colour. The Hessian $H$ below is that of $S_D^0$ relative
to Haar in these axes.

Take $\beta>0$ sufficiently small, then the small losses in (RH),
including $\rho$, sufficiently small relative to $\beta$. Let $B$
be a square of $m_B$ sites per side, with
$m_B\le i^\beta\sqrt X$, in the array where (WT) holds. Take the
subspace $U$ of eigenvalues at most $i^\beta$ of the **restriction**
of $K_*$ to profiles zero outside $B$. Then, off negligible probability,
$$
          H[v,v]\ \ge\ i^{-8\beta}\|v\|_2^2
                        \qquad\text{for every }v\in U .            \tag{SH}
$$
The same holds for polynomially many such squares and choices of
$D$, and for the original angular marginal when $D$ is empty,
allowing a factor two on transfer. No lower cutoff on the eigenvalues
of the flat form is necessary. We use the estimates for the full
rectangular model even when the profiles occupy a smaller square.

*Sizes of the lifts.* Write $L=i^{O(\beta)}$ in this proof. The
constants in this notation are independent of $\beta$ as it decreases.
By the gradient bound following (RH5), Neumann comparison on $B$
and the cosine eigenvalues,
$$
          d=\dim U\le C(1+(\log i)^C m_B^2 i^\beta/X)\le i^{4\beta}.
$$
There is nothing to prove for $d=0$. For unit $v\in U$ the inner
square gradient costs at most $(\log i)^C i^\beta/X$ in squared
norm. In a good starting frame the endpoint rotations differ from
a common one by $i^{O(\eta)}/\sqrt X$, by (WTG). Add the discrepancies
to the pivots of a flat minimiser. Thus $K_D[v]\le L$ in that frame,
and the same reasoning in reverse converts a flat bound back to
the observed axes. Use $A$ for the minimiser in the starting frame.
By (NS) and (PF2),
$$
     E\le L/\sqrt X,\quad \|A\|_2\le L,\quad
     \|v\|_\infty+\|A\|_\infty\le L/\sqrt X .                      \tag{SH1}
$$
For the supremum of $v$ use the cosine point-to-mean bound on the
**whole** array, whose side count is larger than $\sqrt X$, with
(CL) and the sampled difference estimate. For the last assertion
here are the details of the comparison at an arbitrary edge. With
equal labels use (RH1). Otherwise go from its older end to the
anchor on the other side, using the edge and the younger end's
tree. The younger birth mesh is within a fixed factor of the
edge mesh by sublattice spacing. Compare this return up to the
older birth mesh, always aiming at that same bank as in (RH1).
At the older mesh the path back through the older tree is now
a crossing of logarithmic length. Its value differs by at most
$(\log i)^C E$ from a short normal crossing, by the two bank
returns and curl fillings. At a mesh finer than $a_k$ the ratio
is at most logarithmic since the path crosses the opening. Use
subdivision from $k$ and (RA) in this case. At a coarser mesh
the normal current refinement of (PF1) gives an average of the
fine transports, up to $(\log i)^C E$. Each fine-cell average
$\theta_p$ at resolution $k$ is within $(\log i)^C E$ of a
selected path by (CL) and the point-to-mean estimate on its
$R$ square. This proves (SH1), also at a repeated vertex. Only
a single comparison at a time is required for this supremum.

*Third derivative along a slow geodesic.* We prove that for a fixed
$c_*>0$ independent of small $\beta$,
$$
          |(d/dt)^3 S_D^0(h\exp(tv))|_{t=0}
                            \le L i^{-c_*}.                        \tag{SH2}
$$
Use the free extension (PV) and $F$ of (RH4), now with the minimising
lift. At the starting angle on that extension we can take
$$
  \|\nabla F\|\le L\sqrt X,\qquad
  \|\nabla^2 F\|_{\rm HS}\le LX,\qquad
  \|\nabla^2 F\|_{\rm op}\le LX i^{-c_*}
$$
uniformly, reducing $c_*$ when necessary. Indeed the first bound is
(RH4). For the next two, contract the local third derivatives with
the lift and use its second and supremum norms respectively. The
extra top third derivative costs at most
$L X^{3/2}i^{-\nu}\|A_{\rm top}\|_2\le LX i^{-\nu}$ by (SH1) and the
logarithmic top dimension. Pivot substitutions have bounded derivatives
and use the same local velocity bound. For the extension keep the
affine part and clip the remainder as in (PF3). In a row of the
Hessian the extra diagonal from clipping costs the row sum times
the clipping radius divided by that radius. For the squared sum of
rows use the local bounds before taking the supremum, as in (PF3).
For the gradient use coordinatewise contraction on the remainder
and the bound at the origin. These estimates use only the inner
product and the smaller radii of the two-radius argument.

Solve the vertical equation of (PF4). Its proof now gives
$$
  \|b\|_2\le L/\sqrt X,\quad
  \|\nabla b\|_{\rm HS}\le L,\quad \|\nabla b\|_{\rm op}\le L i^{-c_*}.
$$
All are uniform in the free variables. At the starting angle move
the free logs by the fixed lift plus $b$, with velocities evaluated
at the start. Continue by a cutoff inside the chart. There is no
finite displacement requirement for this differentiation. On the
inner product the first derivative of the transformed potential
including the negative log Jacobian is exactly the constant
$\mathbb E_V F$. Off it all derivatives through third order needed
for the moving density are polynomial, with negligible conditional
mass. Thus in the third derivative formula for the log integral
both the covariance with the first derivative and its third centred
moment are negligible. The third derivative of the negative log
Jacobian on the product is bounded by
$2\|\nabla b\|_{\rm op}\|\nabla b\|_{\rm HS}^2\le L i^{-c_*}$.
These statements concern the compact retained integral. The extended
one is used only for the vector field.

For clarity, the third derivative of the joint potential along this
motion also gains a power. Denote the total linear lift by $A'$,
including the zero-sum pivot completion for $b$. It satisfies (SH1)
by the local upper bound on $Q$. On each local product include
any incident pivot paths. The first derivatives of the gauged logs
have total second norm at most $L/\sqrt X$ by the closed-path bound
and (SH1). Their second derivatives have total second norm at most
$L/X$ by (RH1), using the supremum bound on one entry of each
bracket, and the chart radius times the squared local velocities.
Their third derivatives have total **first** norm at most $L/X$.
Indeed at zero the cubic log product is a sum of nested brackets,
bounded in sum by (RH2) times $L\|A'\|_\infty$. Moving away from
identity costs at most the chart radius times $L\sum_e|A'_e|^3$.
For a pivot substitute its product formula before this calculation,
regarding the path sum as the additional angular velocity. On the
enlarged neighbourhood the path sum has the same decomposition
(RH1) by telescoping the labels. The derivative bounds of the log
products through order four cost only powers of the path lengths.
The chain rule now costs at most $L/\sqrt X$ on reverse factors
and an additional $L i^{-\nu}$ at the top. The free Haar logs cost
at most $L\sum_e|A'_e|^3$. This proves (SH2).

*Differentiating the matrix.* Let $e_a$ be an orthonormal eigenbasis
of $U$, fixed given the observations, and use the invariant derivatives
$D_a$ along its right translations. Write $H_U$ for the compression of
$H$. We claim
$$
      \max_{a,b,c}|D_a(H_U)_{bc}|\le L i^{-c_*} .                   \tag{SH3}
$$
Polarisation of (SH2) bounds the completely symmetrised third
derivative. Interchanging two of the invariant derivatives adds a
second derivative with a bracket. On symmetrising this second
derivative the additional term is a score in a nested bracket.
We bound both terms.

For two basis directions with linear lifts $A,B'$ use the link array
$C_e=(s_{e_+}-s_{e_-})[A_e,B'_e]$. It respects all the frozen zeros.
By (RH1) its leading term in a neighbourhood is the label difference
times the bracket of the two local vectors, since the cube of a label
difference equals itself. One may choose the two local vectors on a
neighbourhood containing both labels by using any one edge between
the labels when the graph is connected. Equivalently clip the local
vectors radially at the maximum entry size, which only decreases the
entry errors for nonzero label differences. Hence the total second
norm of the new remainders is at most $L/X$ by (SH1). For pivot
paths the resulting sums agree with the bracket of the two angular
velocities up to the same second norm error. Correct it on the pivots.
All flat local cycles kill the label gradient, so the corrected lift
has $Q$ at most $L/X$. Thus the bracket direction has $K_D$ at most
$L/X$ and squared norm at most $L/X$. By (RH) and polarisation in
the form $K_D+i^\epsilon 1$, its Hessian pairing with a basis vector
is at most $L/\sqrt X$.

For scores let $s_w=D_w S_D^0$. In a direction determined by the
observations, Haar integration by parts gives
$\mathbb E s_w^{2p}=(2p-1)\mathbb E s_w^{2p-2}H[w,w]$.
On the common good set (RH) bounds the Hessian by $L$ for the
basis directions and by $L/X$ for nested brackets of three basis
directions, the latter by the pivot-only competitor and their norm
$L/X$. These norms use the observed axes and are unchanged by
pointwise orthogonal frame changes respecting brackets. On the
complement all terms are polynomial for fixed $p$. Hölder and
arbitrarily high fixed moments therefore bound the corresponding
scores off negligible mass by $L$ and $L/\sqrt X$, allowing $i^\beta$
of slack. The lists are polynomial. This gives (SH3). In particular
the replacement of symmetrised derivatives by ordered ones does
not assume commuting colours.

*Spectral selection.* Put $s=(s_{e_a})$ and let $z$ be the orthogonal
projection of $(\mathcal O_l Z_l^k)$ onto the chosen basis. The sample
version of (WRP) or the simultaneous cosine bounds preceding (WTC)
give
$$
       \|z\|\le i^{2\beta},\qquad
       \|(D_a z_b)_{ab}-1\|_{\rm op}=o(1).
$$
Indeed apply the dual estimate to unit vectors in $U$, at a cost
$(\log i)^C(1+m_B i^{\beta/2}/\sqrt X)/\sqrt n$. The derivative
error is at most $C\max_l|Z_l^k|$ by differentiation of the group
log and compression. Use the smooth continuation from (WA) outside
the log chart. These are joint probability estimates, also with
$D$ retained.

Put $\delta=i^{-8\beta}$ and $P(t)=\mathbb P(\lambda_{\min}(H_U)\le t)$.
For a fixed integer $J_0$ choose thresholds $t_j=\delta(1+j/J_0)$,
$0\le j\le J_0$. Choose a smooth function $\chi$ equal to one below
$t_j$, zero above $t_{j+1}$, between zero and one and with derivative
bounded by $C J_0/\delta$. Set $B_0=\chi(H_U)$ and $T=\mathbb E\operatorname{tr}B_0$.
In its eigenbasis the matrix derivative uses the divided differences
of $\chi$, including at repeated eigenvalues by continuity. Thus
$\|D_a B_0\|_{\rm HS}\le C J_0\delta^{-1}\|D_a H_U\|_{\rm HS}$,
and the derivative vanishes if $\lambda_{\min}>t_{j+1}$.
All these derivatives are polynomial even on the discarded set
by the compact kernel bounds. The two integrations by parts are
$$
 \begin{split}
 \mathbb E s^* B_0 s
   &=\mathbb E\operatorname{tr}(B_0 H_U)
          +\mathbb E\sum_{a,b}(D_a B_{0,ab})s_b,\\
 \mathbb E s^* B_0 z
   &=\mathbb E\sum_{a,b} B_{0,ab}D_a z_b
          +\mathbb E\sum_{a,b}(D_a B_{0,ab})z_b .
 \end{split}
$$
Symmetry removes the antisymmetric score derivative in the first
line. By (SH3), the score bounds and $d\le i^{4\beta}$, each last
term is bounded in absolute value by
$C_{J_0}i^{-c_*/2}P(t_{j+1})+O_q(i^{-q})$, decreasing $\beta$
first. All estimates with the projected data were made before
the integrations, so this argument uses no differentiability of
a chosen eigenvector at a crossing.

Let $e$ denote that error bound. The first line gives at most
$2\delta T+e$, and the second at least $T/2-e$. Cauchy-Schwarz
and positivity give
$$
        T/2\le e+\sqrt{(2\delta T+e)(i^{4\beta}T+O_q(i^{-q}))}.
$$
Since $i^{4\beta}\delta=o(1)$, absorption gives
$P(t_j)\le T\le C_{J_0} i^{-c_*/4}P(t_{j+1})+O_q(i^{-q})$.
Iterate, taking $J_0$ large for each requested accuracy. This proves
(SH) without a union bound over the unit sphere.

*What remains after compression.* In the orthogonal decomposition
$U\oplus U^\perp$ within $B$, (RH) gives a positive high block and
(SH) a positive low block. The latter concerns $H_{UU}$, whereas
minimising in the higher angular frequencies gives
$H_{UU}-H_{U\perp}H_{\perp\perp}^{-1}H_{\perp U}$. The derivatives
of that matrix include the changes of the minimising directions.
In particular (SH3) only summed derivatives over a space of rank
$i^{4\beta}$. It did not estimate a divergence over all the higher
modes. The free links in (RH5) have already been integrated and
are distinct from those angular modes.

<a id="lem-angular-schur"></a>**Eliminating the fast rotations on one square.**
There is a further cancellation if we work in the measured **log**
coordinates and keep the Haar density in the potential. We describe
the argument in detail because the trace over the fast modes is too
large for (SH3) alone. Continue with the full planar array and the
optional frozen coordinates $D$ of (RH). Use both bank transports
and the observed mean $C_B$ of `lem-relative-primitive`, taken once
on the whole array. Use local coordinates
$$
          x_l=\log(C_B^{-1}Y_l)
$$
on each sheet of the quotient, with right axes as in (WT). Freeze
the observed data. The sheet label is discrete, and no agreement of
different sheets is used. Denote by $J$ the negative log density in
these coordinates **including** the Haar factors. Denote by $H$ its
ordinary Euclidean Hessian, restricted to velocities supported on a
square $B$ of $m$ sites per side. Take
$$
     m\le i^\zeta\sqrt X,\qquad
     0<\rho\ll\eta\ll\zeta\ll\beta\ll 1 .
$$
The small powers in the chart constructions can be decreased in that
order of dependence. The following is a local assertion at a sample,
with no imposed values on the rotations outside the square except
their sampled values:
$$
              H\ \ge\ i^{-\beta/4}(1+K_*)\quad\text{on }B .          \tag{AH}
$$
Here $K_*$ is restricted by zero extension. A constant factor in (AH)
can be absorbed by the slack below. The probability exception is
negligible, including polynomial lists of squares and $D$'s. As for
(RH), for $D$ empty the statement transfers to the original marginal.
In (PF8) include the first differences as well as the symmetric
second differences for the coordinate change. In what follows
$L=i^{O(\zeta)}$ with exponents independent of $\beta,\zeta$.
Choose the losses so that every such factor is smaller than
$i^{\beta/100}$, including the products used below.

*First comparisons.* In the starting frame the angular coordinate
substitution on each path has the form $g_1\exp(x_l)g_2$. Up to
central elements and a common conjugation the two multipliers are
within $L/\sqrt X$ of one by (WTG) and the mean estimate in
`lem-relative-primitive`. Indeed the two endpoint changes are
each close to their respective constants and the inserted mean
aligns the constants. Choose the central lifts to agree with the
small product at the starting sample. In particular the differential
of its log differs from the identity by $L/\sqrt X$, and its
second differential is $O(L/\sqrt X)$, since the identity substitution
is linear in logs. Use the proof of (RH) with these substitutions,
using **observed** velocities for the flat minimiser throughout.
The same pivot errors apply. The Haar derivatives cost a bounded
diagonal term. We obtain
$$
     |H[v,v]-K_*[v]|\le i^{-c}K_*[v]+L\|v\|_2^2 .                 \tag{AH1}
$$
The proof of (SH2) gives
$$
      |J'''[v,w,z]|\le L i^{-c_0}
       \quad(\|v\|_G,\|w\|_G,\|z\|_G\le1),\qquad G=1+K_* ,          \tag{AH2}
$$
for $c_0>0$ fixed independently of $\beta$. In fact (SH1) used only
the bound for the flat lift, (CL) and the whole-array size. The
log substitution gives the same log product calculation with fixed
extra factors. Apply Euclidean polarisation. The letter $G$ in the
rest of this argument denotes the norm matrix.

Let $U$ be the spectral subspace in (SH), $W$ its Euclidean orthogonal
complement on $B$, and $w_a$ any $G$-orthonormal basis of $W$.
The key estimate has two summed slots:
$$
       \left(\sum_{a,b}|J'''[v,w_a,w_b]|^2\right)^{1/2}
                    \le L i^{-c_1\beta}\|v\|_G .                  \tag{AH3}
$$
We may take $c_1=1/2$ for $\beta$ sufficiently small. We prove it
next. All comparisons are on the same good fibres as (RH), with
polynomially small exceptional masses to arbitrary order.

*Array estimates.* Write $A_v$ for the constant flat minimising lift
and $A$ for the matrix with columns $A_{w_a}$. Throughout assume
$\|v\|_G\le1$. We use row norm to mean the maximum second norm of
one row. For the stack $C$ of local gauged logs with linear pivot
completion, let $P=C'(0)$ in the flat coordinates. Thus
$Q=P^* q P$ with $q$ block diagonal of norm at most $LX$.
Use the same notation for the linearisation on completed link
arrays. We have
$$
 \|A\|_{\rm HS}\le L,\quad \|A\|_{\rm op}\le L i^{-\beta/2},
 \quad \|A\|_{\rm row}+\|P A\|_{\rm op}\le L/\sqrt X .              \tag{AH4}
$$
Indeed $\sum_a\|w_a\|^2\le L$ by the cosine comparison and
$\sum_{p\ne0}|p|^{-2}\le C\log(2m)$ on the two-dimensional index
square, since $m^2/X\le i^{2\zeta}$. The dimension is $O(m^2)$.
Apply (PF2) first to the sum and then to a unit combination using
the high eigenvalue cutoff. The row bound is (SH1) by duality on
the same combinations. The last bound follows from the closed-path
estimate of (RH3).

The free motions $b_a=b_{w_a}$ of (SH2) can be used simultaneously:
the scalar extension for $F$ is linear in the direction, as is the
equation for $b$. At each free configuration,
$$
  \sum_a\|b_a\|_2^2\le L/X,\qquad
  \sum_a\|\nabla b_a\|_{\rm HS}^2\le L .                           \tag{AH5}
$$
For the first bound sum the squared gradient estimates for $F$.
Away from the top the cost is $LX\|A\|_{\rm HS}^2$. At the top
use $LX^2\|P_{\rm top}A\|_{\rm HS}^2\le LX$ by the logarithmic
number of top rows in (AH4). For the second use
$\sum_a\|F_a''\|_{\rm HS}^2\le LX^2$ by local incidence and (AH4).
For the larger third derivatives of the top use the logarithmic
number of rows of $A_{\rm top}$ and its row bound. These estimates
also hold for the sum of the individual suprema in the free
variables, since the bounds use the fixed lifts row by row. The
remainder clip preserves them as in (SH2). Apply the two equations
of (PF4), including (PV) contracted against $b_a$. This gives
(AH5), with the same bounds on the linear pivot completions of
$b_a$.

*Reduction of the third derivative tensor.* Apply the compensated
third derivative formula of (SH2) by polarisation. At each integration
point take the two fast slots as a matrix indexed by $a,b$.
All estimates below are in Hilbert-Schmidt norm on this matrix.
The Jacobian trace costs at most
$C\|\nabla b_v\|_{\rm op}\sum_a\|\nabla b_a\|_{\rm HS}^2\le L i^{-c_0}$.
The discarded terms are negligible even after the polynomial count.
We claim the only terms still needed, up to $L i^{-\beta/2}$, are
$$
 \left\langle q P A_{w_b}, C''_0[A_v,A_{w_a}]\right\rangle
                    +(a\leftrightarrow b) .                        \tag{AH6}
$$
Here $C''_0$ means at identity **including** the product substitution
for the pivot with angular log as independent coordinate. In particular
the output on a complete joining path is the prescribed log exactly.

For details let $D$ in the following bounds on arrays stand for
the stack of first differentials in the fast slots after compensation
and pivot substitution, temporarily distinct from the list of frozen
links. Then $\|D-PA\|_{\rm HS}\le L/\sqrt X$ by (AH5), the chart
radius and (AH4). In particular $\|D\|_{\rm op}\le L/\sqrt X$.
The total fast link velocities have the same bounds as $A$ in
(AH4) for their row, operator and Hilbert-Schmidt norms. The
compensated slow velocities have second norm at most $L$, supremum
at most $L/\sqrt X$, and their first gauged differential has second
norm at most $L/\sqrt X$. We use the elementary bound
$$
      \|B_1^*\,{\rm diag}(f)\,B_2\|_{\rm HS}
         \le \|B_1\|_{\rm op}\|f\|_2\|B_2\|_{\rm row} .
$$
It applies to local tensors by listing their slots separately:
a sum over offsets inside a factor and row repetitions costs only
logarithmic powers by incidence. In particular it applies to the
paths in the product maps.

The third derivative of a reverse potential on three first gauged
differentials costs $LX X^{-3/2}$. The top costs an additional
$L i^{-\nu}$. The first derivative on a third product differential
costs $L\sqrt X\,i^{-\beta/2}/\sqrt X$ by taking the slow velocity
in second norm and one fast entry in row norm. The same bound
covers the Haar terms. The second derivative on the first slow
differential and a second fast-fast differential costs
$LX X^{-1/2}i^{-\beta/2}X^{-1/2}$.

For the other two terms the matrix of second slow-fast product
differentials has operator norm at most $L i^{-\beta/2}/\sqrt X$
and Hilbert-Schmidt norm at most $L/\sqrt X$. The first bound
uses the slow supremum, the second the slow second norm and the
fast row norm. Thus replacing $D$ by $PA$ costs $L i^{-\beta/2}$
and replacing the potential Hessian by $q$ costs $L i^{-c_0}$
by the local estimates in (RH3). Replacing the second differentials
by the flat ones on the constant lifts costs $L/X$ in the norm
of their stack: use the extra chart radius, the slow correction in
second norm times the fast row bound, and the fast correction in
Hilbert-Schmidt norm times the slow supremum. Pairing against
$qPA$ costs at most $L\sqrt X$ times that error. This proves (AH6)
with the asserted accuracy.

*Cancellation in (AH6).* Fix a sufficiently small constant $\gamma>0$
independent of $\beta$, with $\beta\ll\gamma$, and put $d_0=i^\gamma$.
We give the locality details for the cancellation. Extend the selected
values $v_l$ to the tangential plane by nearest squares, using nearest
boundary values outside the rectangle. Smooth by a positive smooth
average of radius $d_0g$. Multiply by a smooth cutoff of the spatial
normal equal to one up to $d_0g$ from the centre and zero past $2d_0g$.
Call this Lie field $V$. It has supremum $L/\sqrt X$ and Lipschitz
constant $L/(\sqrt X d_0g)$. Use $V_P$ at each factor centre and
$V_e$ at each link midpoint. The smoothing and cutoff here are just
for the linear variations, with no change of the conditional law.

In the linear slots of a factor subtract from $A_v$ the gradient
$(s_{e_+}-s_{e_-})V_P$; in the angular slots subtract $V_P$.
The second norm of all the resulting remainders on the stack is
at most $L i^{-\gamma/2}$, reducing $\gamma$ initially so that
$d_0^4/\sqrt X\ll i^{-\gamma}$. Here are the counts.

* When the older endpoint was born at mesh at most $d_0^{1/2}g$,
  the comparison in (SH1) for differing labels gives the value of
  a local crossing within $(\log i)^C d_0^{1/2}g$. All selected
  values entering the smoothing there are within $C d_0 g$ of
  that crossing. They differ from its value by the local curl,
  return and refinement errors and differences on the full $k$
  grid. For the squared sum one must retain locality in this
  statement. A level path comparison and its refinements use
  the straight-step discrepancies and elementary curls only
  within $(\log i)^C d_0 g$ of the starting point: the translated
  currents and the return currents in (CL) travel a geometric
  sum of the spacings. For an individual comparison Cauchy-Schwarz
  costs logarithmic powers times the second norm of those arrays
  there, using the contraction of the translated currents. For
  the grid differences one may use a path of at most $C d_0$
  steps and the same local bound with an extra factor $C d_0$.
  The top of the comparison may use a short path at a mesh finer
  than $a_k$; in this case the ratio is logarithmic as in (SH1).
  All fine current comparisons are made on the same rectangle
  with the inward convention of (PF1).
  In one box of side $d_0g$ there are at most
  $(\log i)^C d_0^4$ such entries with differing labels, even at
  meshes much finer than $g$. Indeed an endpoint with the opposite
  label requires a birth mesh at least $g/(\log i)^C$ if the
  current mesh is smaller than that. Only the very same old vertex
  can recur on the finer levels. The angle slots have the simpler
  two-dimensional count. Summing over boxes with bounded enlargements
  gives a second norm at most $L d_0^3/\sqrt X$, by the global step
  bounds of (CL). Same-label entries use (RH1) directly.
* For a differing-label edge with older mesh $a'>d_0^{1/2}g$, the old
  site is within $(\log i)^C a'$ of the opening in both normal
  coordinates. This follows from the two birth paths. We only need
  to count these edges near $B$: for $A_v$ on a much larger array
  the following additional observation is necessary. If the comparison
  crossing and its current refinement have no selected square in $B$
  in their $(\log i)^C a'$ enlargement, their values are bounded
  by the local errors alone. Indeed use the average over $k$ cells
  and subtract the zero selected values within their $R$ squares by
  (PC). The sum of squares of these errors, over all such older
  sites at a fixed birth and final level, is at most
  $(\log i)^C(1+n_*) E^2$. The enlargements have logarithmic
  overlap on the birth grid, and one old site has logarithmically
  many incidences at the final level. This uses the averaged
  refinement, not an individual path of length $a'/a_k$.
  Otherwise, including any factor with nonzero $V_P$, there are
  at most
  $$(\log i)^C(1+(mR+d_0g)/a')^2$$
  entries at this pair of levels. Each costs $L/\sqrt X$ by (SH1).
  Sum over levels to obtain the stated bound.

We also need a consistent multiplication on the links shared between
factors. In the array of fast slots,
$$
 \left(\sum_{P,e\in P,a}|V_P-V_e|^2 |(A_{w_a})_e|^2\right)^{1/2}
                     \le L i^{-\gamma/4}/\sqrt X .                \tag{AH7}
$$
On meshes up to $d_0^{1/2}g$ use the Lipschitz bound and the
Hilbert-Schmidt bound in (AH4). On larger meshes $a$ the number
of relevant entries is at most
$(\log i)^C(1+(mR+d_0g)/a)^2(1+d_0g/a)$
by the retained time depth. Use the row bound of (AH4) and the
supremum of $V$. The square root of the last count is at most
$L\sqrt X\,d_0^{-1/4}$, giving (AH7).

On a single factor apply the site change
$\exp(-t\psi_x)U_e\exp(t\psi_y)$, $e=(x,y)$, with
$\psi_x=(s_x-1/2)V_P$. The mixed derivative of the ordinary log
link coordinate at identity in a fast direction $A_w$ is
$$
          \Delta_{P,e}(w)=\tfrac12[(A_w)_e,\psi_x+\psi_y] .
$$
This follows by multiplying the three exponentials through degree
two. The same product rule on the full path has zero mixed
derivative in the angular log coordinate, since its endpoint
labels are 0 and 1. The gauged cycle logs change by simultaneous
conjugation at the local root. Consequently with the pure label
gradient in the first slot the product differential is exactly
$$
          [P A_w,\psi_{\rm root}]-P\Delta_P(w)
$$
on that factor. The second term uses zero angular coordinate,
i.e. the pivots are completed by zero path sums. Include every
incident pivot path before applying the site change. The bracket
terms in (AH6) cancel since the flat Hessian of each normalised
factor is invariant under common conjugation. Replacing the slow
slots by the pure label gradients here costs $L i^{-\gamma/2}$
in (AH6): multiply the second norm of the remainders by the fast
row bound and $\|qPA\|_{\rm op}\le L\sqrt X$.

In the second term replace $V_P$ by $V_e$ on each independent
nonpivot link, using (AH7). The resulting global increment is zero
on every tree, every held link and every frozen nonpivot because
$A_w$ vanishes there. Complete the pivot increments by zero path
sums. This single vertical array is orthogonal in $Q$ to each
$A_{w_b}$ by flat stationarity. Thus both remaining terms of (AH6)
vanish after summing the factors. This proves (AH3).

*The divergence of the minimising rotations.* We return to the
measured Euclidean coordinates. On the good set, $H_{WW}\ge G_W/2$
by (AH1). Write
$$
       V u=(u,-H_{WW}^{-1}H_{WU}u),\qquad A_0=V^* H V .
$$
These letters now refer to matrices on the angular space. Use the
same smooth spectral cutoff $f=\chi(A_0)$ as in (SH), with
$\delta=i^{-\beta/8}$, and set $T=\mathbb E\operatorname{tr} f^2$.
All operations can be made global on a disjoint union of the local
log charts. Cut off inside their fixed radii with spare room, and
use a smooth bounded function of $G_W^{-1/2}H_{WW}G_W^{-1/2}$
equal to the inverse above $1/2$ for the inverse formula. On the
transition regions the estimates are used only with the probability
of the bad set. All first derivatives have polynomial bounds by
divided differences and the compact kernel estimates. In the
integrated identity below one may take a smooth extension of the
vector fields by zero outside these charts. No boundary term comes
from a choice of sheet. We count the dimension of the entire array
only for these polynomial bounds.

On $U$, $\|V\|_{\ell^2\to G}\le L i^{\beta/2}$ by (AH1) and the
inverse bound. On the range of $f$ one has the stronger assertion
$$
                 \|Vu\|_G\le L\|u\| .
$$
Indeed $H[Vu]\le2\delta\|u\|^2$ implies
$K_*[Vu]\le L(\|u\|^2+\|(Vu)_W\|^2)$ by (AH1). Absorb the last
term using the cutoff $i^\beta$ on $W$. In particular the low
part $u$ itself has the same energy bound, by spectral orthogonality.

Use one vector field $b_j=V f e_j$ per Euclidean basis vector of
$U$ and the weighted divergence
$\tau_j=b_j\cdot\nabla J-\operatorname{div} b_j$.
The exact Euclidean integration by parts formula is
$$
     \mathbb E\sum_j \tau_j^2 =
     \mathbb E\operatorname{tr}(f A_0 f)
           +\mathbb E\sum_j\operatorname{tr}((D b_j)^2)            \tag{AH8}
$$
up to negligible cutoff terms. It follows by integrating the
directional derivative of $\tau_j$ along $b_j$ and integrating
the second derivatives of the vector field back once. There is
no assertion that $D b_j$ is symmetric. Bound its trace square
above by the squared Hilbert-Schmidt norm in metric $G$, using
similarity.

The derivative of $A_0$ in direction $w$ is $J'''[w,V\cdot,V\cdot]$
since the other terms vanish by stationarity. Thus by (AH2) and
duality in $G$, the sum of squares of all the derivatives of its
entries in a $G$-orthonormal basis is bounded by
$L d^2 i^{2\beta-2c_0}$. This use of duality for a single slot
costs no high rank. The divided differences for $f$ cost at most
$C_{J_0}/\delta$. Therefore the derivatives falling on $f$ in
$b_j$ cost at most $C_{J_0} i^{-c_0}$ in total squared norm, on
$\{\lambda_{\min}(A_0)\le t_{j'+1}\}$ for the current pair of
thresholds $t_{j'},t_{j'+1}$, and zero otherwise. Here take
$\beta$ sufficiently small relative to $c_0$.

For the other derivatives differentiate the high stationarity
equation at fixed $u=f e_j$:
$$
          (D_w V)u=
          (0,-H_{WW}^{-1} J'''[w,Vu,\cdot]|_W).
$$
For $w$ running over a $G$-orthonormal basis of $W$, (AH3) and
the high inverse bound cost at most $L i^{-\beta}\|f e_j\|^2$
in squared norm. For $w$ in the remaining $d$ directions (AH2)
and duality suffice. Thus with $P(t)=\mathbb P(\lambda_{\min}(A_0)\le t)$
we have
$$
       \mathbb E\sum_j\tau_j^2\le (2\delta+L i^{-\beta})T+
                  C_{J_0}i^{-c_0}P(t_{j'+1})+O_q(i^{-q}).          \tag{AH9}
$$

Finally take $z$ the projection of $(\mathcal O_l Z_l^k)$ onto $U$
as in (SH). The measured-log coordinate change gives
$\|Dz-\Pi_U\|_{\ell^2\to\ell^2}=o(1)$ on the good set, since its
derivative is the identity up to $O(\max_l(|x_l|+|Z_l^k|))$.
Moreover $\|z\|\le L i^{\beta/2}$ and
$\|fz\|^2\le L\operatorname{tr} f^2$ by (WRP), since for unit $u$
in the range of $f$ we have $K_*[u]\le L$ and $m\le i^\zeta\sqrt X$.
In pairing the divergences with $fz$ the error from $Dz-\Pi_U$
needs a small qualification: use $\|Vu\|_2\le 2\|u\|_2$ on the
range of $f$, by the absorption bound for the $W$ component.
Consequently
$$
   \mathbb E\sum_j\tau_j(fz)_j
      =\mathbb E\sum_j D_{b_j}(fz)_j
      \ge T/2-C_{J_0}i^{-c_0/4}P(t_{j'+1})-O_q(i^{-q}) .
$$
The terms differentiating $f$ use the preceding derivative estimate
and the polynomial powers of $i^\beta$ for $z,V,d$. The other
terms give the trace since $\Pi_U V=1$ on $U$.
By Cauchy-Schwarz and (AH9) the square of the left hand side
is at most $(LT+O_q(i^{-q}))$ times the right hand side of (AH9).
Absorb the term with $L\delta=o(1)$ exactly as in (SH). Since
$P(t_{j'})\le T$ up to negligible mass, iteration proves
$A_0\ge\delta$ off negligible probability.

For $v=Vu+w$, $w\in W$, we have both
$H[v]\ge\delta\|u\|^2+\|w\|_G^2/2$ and
$H[v]\ge K_*[v]/2-L\|u\|^2$ by (AH1) and high absorption.
Take a convex combination with weight $\delta/(4L)$ on the second
bound, increasing $L$ to at least one. This proves (AH). The case
of an empty low space uses (AH1) alone.

*Scope.* This calculation uses the product chart on two full
rectangular banks and all pins across the opening. It estimates
the angular Hessian after normalised free integration at a sample,
including the adjustment of every higher angular mode **within**
the prescribed square. It does not identify a joint convex extension
in the unfrozen endpoint variables, give a bound on a sum of
overlapping square restrictions for nonlocal kernels, or handle
a partial joining front.

<a id="lem-angular-probe"></a>**The inverse in a prescribed direction.**
The power loss in (AH) can be removed up to an arbitrarily small
power for each prescribed unit vector $a$ supported on $B$, in
the same Euclidean coordinates. For $\sigma>0$, simultaneously for
a polynomial list of deterministic directions, the estimate is
$$
              a^*H^{-1}a\le i^\sigma                              \tag{AP}
$$
off negligible probability. In particular the squared projection
onto any $N_0$ such orthonormal directions costs at most
$N_0 i^\sigma H[v,v]$ for **every** variation $v$ on the square.
Here $\sigma$ may be much smaller than $\zeta$. We give the details
because using $\max_l|Z_l^k|$ for the error in a differentiated
reading would tie this accuracy to the small pin spacing exponent.

*Differential of the measured error.* Write $e_l=\mathcal O_l Z_l^k$
in the quotient as in `lem-relative-primitive`. In the central charts
$$
            D e_l = R(e_l) L(x_l),\qquad
            R(0)=L(0)=1 .
$$
Here $L(x)$ takes log increments to right multiplication velocities
and $R$ is its inverse at the indicated log. Extend $R$ equivariantly
and smoothly with bounded norm outside the chart. Denote by $P_0$
averaging on endomorphisms under conjugation by the adjoint group.
Let $M_l=\mathbb E P_0 R(Z_l^k)$, a deterministic matrix commuting
with the adjoint action. Use the original joint law and the smooth
log convention for this expectation. We have $M_l=1+o(1)$ uniformly
by `lem-retained-join`. No scalar commutant assumption is needed.

The centred matrices $R(e_l)-M_l$ satisfy for arbitrary deterministic
matrix weights $A_l$, for each fixed $p$,
$$
  \left\|\sum_l\langle A_l,R(e_l)-M_l\rangle\right\|_p
                 \le C_p(\log i)^C\left(\sum_l|A_l|^2\right)^{1/2}. \tag{AP1}
$$
For the invariant component use the last part of (WM) on bounded
centred local readings. Its proof by the wall differences after
(WPW) uses just their $p$ norms and has no factor $1/\sqrt n$ for
general bounded readings. The observed transports disappear under
$P_0$. For the orthogonal complement apply the proof of (WT) to
the orthogonal action $B\mapsto{\rm Ad}_g B\,{\rm Ad}_g^{-1}$ on
that complement. To spell out the representation issue, the
untransported reading $(1-P_0)R(Z_l^k)$ uses the same local history
and private seeds as $Z_l^k$. Changing to the true frame acts at
its root by this representation. In (WT1) the one-box expectation
after integrating the private kernel and the isotropic cycle vector
is invariant and hence zero in the complement. The scalar moment
argument applies componentwise, the passage to the measured paths
uses bounded first derivatives of the representation, and every
regrouped sum is still in the complement. Start with the fixed
bound on $R$, without a factor $1/\sqrt n$. This proves (AP1).
The polynomial list of moment estimates below transfers by joint
variation before conditioning. The matrices $M_l$ need not be
recomputed in the replacement law.

Put $a'_l=M_l^{-*}a_l$ and $Z_a=\sum_l\langle a'_l,e_l\rangle$.
For every fixed $\sigma>0$, off negligible probability,
$$
 |Z_a|\le i^{\sigma/8},\qquad
 |D Z_a[w]-\langle a,w\rangle|
                  \le i^{-c_2}\|w\|_G \quad\text{for all }w        \tag{AP2}
$$
where $c_2>0$ is independent of small $\beta$. The first assertion
is (WT). The $L(x_l)-1$ term costs at most $L/\sqrt X$ by `lem-relative-primitive`.
For the centred term extend by zero to the whole array of side
$m_0$. In its normalised cosine basis $\phi_j$ the coefficient
of the centred covector has $p$ norm at most
$C_p(\log i)^C/m_0$ by (AP1) and $\|\phi_j\|_\infty\le C/m_0$.
Weight its squared coefficients by $(1+X\lambda_j)^{-1}$ with
$\lambda_j$ the Neumann difference eigenvalues. The sum of these
weights is at most $C(1+m_0^2\log(2m_0)/X)$. Minkowski, the
whole-array gradient bound after (RH5) and $m_0\ge\sqrt X$ give
the asserted dual bound by high fixed moments. This uses zero
extension of $w$ to its original full array, as in the definition
of $K_*$. It is valid also for $w$ selected from the field.

*Integration in the inverse direction.* On the good set set
$u=H^{-1}a$ and $r=a^*u$. Then
$$
 \|u\|_G^2\le i^{\beta/4}r,\quad r\le i^{\beta/4},\qquad
 D_w u=-H^{-1}J'''[w,u,\cdot],\qquad
 D_w r=-J'''[w,u,u].
$$
As before use a smooth spectral extension of the inverse in metric
$G$, now below $i^{-\beta/4}$, and a chart cutoff. We have
$$
 \|G^{1/2}(Du)G^{-1/2}\|_{\rm HS}^2
     \le i^{\beta/2}(L i^{-\beta}+2d L i^{-2c_0})\|u\|_G^2
     \le L i^{-\beta/4} r .                                       \tag{AP3}
$$
Indeed both fast slots use (AH3). When one of the two slots is
low there are at most $2d$ rows or columns, each controlled by
(AH2) and duality. Also $\|Dr\|_{G^{-1}}\le L i^{-c_0}\|u\|_G^2$.
This is why a scalar third derivative bound alone would not have
been sufficient.

Assume $\sigma<\beta/4$, since larger exponents follow. Use a smooth
increasing cutoff $\chi(r)$ between successive thresholds in
$[i^\sigma/2,i^\sigma]$ spaced by $i^\sigma/(2J_0)$, equal to zero
below the lower threshold $t$ and one above the higher threshold
$t'$. Write $T=\mathbb E\chi^2 r$ with the chart cutoffs understood,
$P(t)=\mathbb P(r\ge t)$, and $b=\chi u$. All terms outside the
good event cost negligible mass times polynomial factors, including
the derivatives of all cutoffs. For
$\tau=b\cdot\nabla J-\operatorname{div} b$, (AH8), (AP3) and the
bound on $Dr$ give
$$
   \mathbb E\tau^2\le 2T+C_{J_0} i^{-c_0}P(t)+O_q(i^{-q}).
$$
Pair this divergence with $\chi Z_a$. By (AP2) its derivative term
from $Z_a$ is at least $T/2$ up to negligible error, since
$r\ge i^\sigma/2$ on the support and
$i^{-c_2}\|u\|_G\ll r$ there. The derivative of $\chi$ costs at
most $C_{J_0}i^{-c_0/2}P(t)+O_q(i^{-q})$ after taking $\beta$
sufficiently small. Finally
$\mathbb E|\chi Z_a|^2\le 2 i^{-3\sigma/4}T+O_q(i^{-q})$.
Cauchy-Schwarz and absorption now give
$P(t')\le C_{J_0}i^{-c_0/4}P(t)+O_q(i^{-q})$.
Iterate as in (SH) to prove (AP). As in (AH) the transfer for
$D$ empty uses (PF8) with the first derivatives and the polynomial
inverse bound.

For instance take $m\asymp i^\zeta\sqrt X$ and partition $B$ into
$i^{\zeta/2}$ subsquares up to rounding. Taking one normalised
constant per colour per subsquare gives, for their orthogonal
averaging projection $\Pi$,
$$
          \|\Pi v\|^2 \le C i^{\zeta/2+\sigma} H[v,v].
$$
In units of the selected grid the length
$\sqrt{X i^{\zeta/2+\sigma}}$ is smaller by a power than both the
subsquare side and the whole side if $\sigma<\zeta/2$. This
comparison is for the indicated averages of angular **log**
velocities. It gives no change of variables for the endpoint
records of a ring.

*What has to be compared for the Wilson action.* There are three different
second derivatives. Write $S(\alpha,v)$ in a fixed chart, with $\alpha$ a rotation
coordinate and $v$ the remaining free coordinates including the gauge Jacobian
in the potential when integrating. At a nondegenerate minimum $v_*(\alpha)$
the Hessian of the minimum is
$$
        S_{\alpha\alpha}-S_{\alpha v} S_{vv}^{-1}S_{v\alpha}
                  \quad\text{at }v_* .
$$
This follows by differentiating $S_v(\alpha,v_*)=0$. The Hessian of the negative
log integral, on a fixed domain with differentiation justified, is
$$
       \mathbb E_\alpha S_{\alpha\alpha}
                -\operatorname{Cov}_\alpha(S_\alpha,S_\alpha).
$$
The Hessian required in `lem-density` is the joint Hessian throughout the
extension. In the quadratic case completing the square relates all three.
Small relative error of the **value** of a minimum alone controls none of
its derivatives. Even in a smooth chart the covariance term is present.

There is a useful direct way to carry (GE) through the first of these operations
when working in the same tangent coordinates. At a stationary point for the
free variables, the mixed term in (GW) is needed. Write the flat comparison
block as
$$
              q(b,\xi)=\|b\|_A^2+2(b,B\xi)+(\xi,C\xi)
$$
with $A>0$, and let $D$ be the proposed positive reference energy on the
rotations. If the true tangent form differs by at most
$\epsilon(\|b\|_A^2+\|\xi\|_D^2)$, then after minimisation in $b$ the two
forms differ by at most
$$
           C\epsilon\big(\|\xi\|_D^2+\|A^{-1}B\xi\|_A^2\big)
                         \qquad(\epsilon<1/2).
$$
Indeed minimise the upper and lower comparison forms obtained by adding
and subtracting the error. Their free blocks are $(1\pm\epsilon)A$, giving
the bound by subtraction. This includes the cost of the linear response
of the free variables. Applying it requires the rotation paths to implement
the chosen constraint on $\alpha$ through second order, or accounting for the
first derivative times their coordinate acceleration. The estimate does not
compare the log integral with the minimum.

*Gradient cross term.* One can avoid solving a nonlinear gauge equation for
the displayed covariant gradient. Suppose in a patch, without boundary terms
(for instance for compactly supported variations), the Lie-algebra-valued
one-form $z$ has a linear decomposition
$$
 z=d\varphi+*d\psi,\qquad
 \|\varphi\|_\infty+\|\psi\|_\infty\le L/\sqrt X,\qquad
 \|z\|_\infty+\|d\varphi\|_\infty\le L/(g\sqrt X),
$$
where $L$ is a power of $\log k$. A harmonic or boundary term must be included
if present. Substitute $\theta=\operatorname{Ad}_{\exp(-\varphi)}\eta$.
In the rotated coordinates the connection is
$\operatorname{Ad}_{\exp\varphi}z+\exp(\varphi)d\exp(-\varphi)
=*d\psi+e$ with $\|e\|_\infty\le C L^2/(g X)$ by the derivative of the
exponential. Invariance of the inner product and integration by parts give
$$
 \left|X\int\langle *d\psi,[\eta,d\eta]\rangle\right|
      \le C X\|\psi\|_\infty\int|d\eta|^2 .
$$
The mixed term from $e$ is at most $C L^2 g^{-1}\int|\eta||d\eta|$.
Together these are bounded by
$C L^2 X^{-1/2}(X\|d\eta\|_2^2+g^{-2}\|\eta\|_2^2)$.
The term $X|[*d\psi+e,\eta]|^2$ is still present. Its quadratic coefficient
is a matrix on the Lie algebra. Uniform bounds for the indicated potentials
of the graded Wilson field and their boundary terms are needed here.

*Scope of the moment calculation.* For a patch, `lem-fine-angular` uses
the current contraction and the local sums directly. To obtain instead
a local coefficient $M(s)$ for the **joint graded** Hessian by the
[spatial bridge](../Archive/06-Spatial-reconstruction/YM4_Spatial_Bridge.md#a-first-less-accurate-bridge),
one needs an expansion with summable coefficient bounds, including cross
terms in the Schur complement. The trace bound for $N$ in `lem-mean` does not
provide that expansion. If such a coefficient is obtained with the sign
convention of `lem-mean`, the contraction is
$\langle M(s),\operatorname{ad}_\xi^2\rangle$, with **positive** expectation
for a negative scalar mean matrix. For a fixed block on which $M_B$ has
mean term $-m k^{2c_1}{\rm Id}$ and error $O(k^{2c_1-c_2})$, the corresponding
constant-rotation action difference is bounded below by
$$
 c k^{2c_1}\|1-\operatorname{Ad}_h\|
       \big(\|1-\operatorname{Ad}_h\|-Ck^{-c_2}\big).
$$
This bounds that action difference. To infer a probability for $h$, one
must compare normalised weights including all other variables. A bound at
the minimiser is insufficient. The following recheck pertains to the
smeared readings, independently of this missing identification.

For example let $Z$ be a centred block average of matched curvature products.
If the integration by parts of (2) of the bridge gives, for even $q$,
$$
 \mathbb E Z^q\le C_q\ell^C\big(k^{-2c_1}\|Z\|_q^{q-2}
                     +k^{-c}\|Z\|_q^{q-1}\big)+C_qk^{-q^2},
$$
then $\|Z\|_q\le C'_q k^{-c'}$ with $0<c'<\min(c_1,c,1)$ by considering
which summand dominates. This is enough for arbitrary inverse powers at
threshold $k^{-c'/2}$ by increasing $q$. In the matched-product calculation
the derivative on the companion reading cancels the mean and that on the
other factors is summed with the bounded covariance rows. Those estimates
would have to hold for the proposed Hessian coefficients as well.

The identity (2) is the integration by parts of `q-sums`. The bound (3) uses
[the spatial reconstruction](../Archive/06-Spatial-reconstruction/YM4_Spatial_Proxy.md). Its steps are these:

* The gauge in a block of side $b$ minimises the sum of the squares of the links. With $D_*$ the sum of the
  squared errors of the finer links, Poincaré's inequality gives
  $\sum|G_x-1|^2\le Cb^2D_*$ in the block and $CbD_*$ on a face. So the nonlinear error of a coarse link is at
  most $Cb^{-1}D_*$.
* The linear error is a mean over translated segments, whose weights have the second norm $b^{-1/2}$. By
  `q-sums` it is at most $C_pB^{3/40}b^{-1/2}$ times the error of a
  link.
* Links with an error above $b^{-3}$ are rare. More than $CB^{3/20}$ of them in a block occur with probability
  $j^{-p}$. They contribute
  $b^{-1}B^{3/20}b^{3/p}$, which is small for $p\ge8$.
* The new error of each scale enters with the weights $(b/s_l)^{-1/2}$, which have a bounded sum. So the
  errors do not accumulate.

For curvatures smeared on the scale $s$ the error is $C_pb^{3/40}B^{1/10}s^{-1/2}$. Here $s$ is a power of
$k$, and $b$ is at most $k^{c_1}s$ with a small $c_1$.

<a id="q-sums"></a>**`q-sums` (archive, rechecked).** Let $A_x$ be bounded local readings
with values in the Lie algebra, at the spatial sites of a box of side $B=i^\delta$ at mesh $a_i$, with
$\sup_x\|A_x\|_p\le t$. In a common frame
$$
  \Big\|\sum_xc_xA_x\Big\|_p\le C_p\big(B^{3/40}\|c\|_2+B^Ci^{-1/8}(\log
  i)^C\|c\|_1\big)\,t+O_q(i^{-q})\|c\|_1 .
$$
Source: (1) of [the local sums](../Archive/04-Wilson-RG/YM4_RG_Local_Sums.md). I have rechecked the argument
there from (3) to the end:

* the bound of $\Sigma-1$, by summing $|x-y|^{-4}$ over separated sites in three dimensions,
* the comparison (7) of independent copies, where the leading terms cancel because $A^{\rm t}\mathfrak S^{-1}$
  is antisymmetric and $A$ has trace zero,
* the splitting (9), with $a^2+(1-a^2\Sigma^{-1})\Sigma=\Sigma$ and $\|T\|\le CB^{-98/1000}$, which is below
  the allowed shift $B^{-1/25}$,
* the vanishing of the means, by a global rotation and because the Lie algebra has no centre,
* the exponent $\frac3{40}$, from $CB^{3/20}$ colours and Cauchy–Schwarz.

Its inputs are in [the packet calculation](../Archive/04-Wilson-RG/YM4_Packet_Suppression.md) and two notes
used there. I have rechecked them for $X_i\ge ci^{1/4}$ and $R_0=i^{1/400}$:

* *The integration by parts* (3). The cut-off variation costs $R_0^{-5}$ on a volume $R_0^4$, and it is paired
  with a potential of size $P\sqrt{R_0}$. So the error is $P^2R_0^{-1/2}$. The nonlinear errors are at most
  $PR_0^{6}X^{-1/2}\le i^{-1/10}$.
* *[The averaged plaquettes](../Archive/04-Wilson-RG/YM4_RG_Curvature.md).* The error of level $l$ enters with
  the weight $b_l^{-2}$, and the errors add up to $C\sum_lP/(Rb_l)\le CP/R$.
* *[The score](../Archive/06-Spatial-reconstruction/YM4_Frame_Synchronisation.md).* The Taylor error is $R^4b^2X^{-1/2}$. The bound of the plaquettes is `lem-single` with $B=6$. The local form of the density is `p-mandatory`.
* *The local reverse comparison.* It is the argument of `p-step` with a shell of width $i^\eta$ in place of
  bands of width $j^{45}$. In a neighbourhood of radius $i^{40}$ there are no bad plaquettes, off an event
  smaller than every power, by `lem-single`. Then `p-convex` gives the error $e^{-ci^\eta}$ up to powers.
* *The filling* (6). It uses the Poincaré inequality on a box and a cutoff.

So `q-sums` rests on the infinite-volume paper and on lemmas proved in this note. In `est-mass` only the
integration by parts is used, in the
form (2) of the bridge.

<a id="lem-mass"></a>**Lemma `lem-mass`.** Let $V$ satisfy the bounds of `est-mass` on every block of side
$k^{c_1}g$, with $c_1\le\frac1{16}$, and let $c\le m_0\le C$. Then
$$
  g^{-2}\Big|\int V|\theta|^2ds\Big|+\ell^Cg^{-1}\int|\theta||\nabla\theta|ds
    \le\ell^C\big(k^{-c_2}+k^{-1/16}\big)\Big(X\int|\nabla\theta|^2ds+m_0g^{-2}\int|\theta|^2ds\Big).
$$

*Proof.* Work entrywise for a matrix $V$, bounding the two derivative terms of
$\langle\theta,U_i\theta\rangle$ by $2\|U_i\||\theta||\partial_i\theta|$.
By `p-strength` $X\ge ck^{1/4}$. On a block write $V=\bar V+\operatorname{div}U$, with the average
$\bar V$ and $U\cdot\nu=0$ on the
boundary. One can choose $|U|\le\ell^Ck^{c_1}g$. The part with $\bar V$ is at most
$k^{-c_2}g^{-2}\int|\theta|^2$. The other
part is at most
$$
  2g^{-2}\int|\theta||U||\nabla\theta|\le\ell^Ck^{c_1}g^{-1}\int|\theta||\nabla\theta|
     \le\ell^Ck^{c_1}(m_0X)^{-1/2}\Big(X\int|\nabla\theta|^2+m_0g^{-2}\int|\theta|^2\Big),
$$
and $k^{c_1}X^{-1/2}\le Ck^{1/16-1/8}$. The second term on the left is smaller. $\square$

So the random part of the mass is small compared with the mean mass and the gradient together, although it is
of the same size as the mean mass at every point. The free form gets the additional term
$\frac12m_0g^{-2}\int|\theta|^2$, and the rest is part of $R$.

<a id="lem-slit"></a>**The free comparison with a positive rotation term
(`lem-slit`).** Here is the fixed-ratio version for a flat row. Use the free
curvature energy, with the factor $X$ divided out, and add
$$
          e_B^{-2}\|\Pi_g\theta\|_2^2,\qquad
          e_B=(X/m_0)^{1/2}g .
$$
Here $\theta$ is the **linear** transport between the two held portions in
their fixed gauges, $\Pi_g$ is orthogonal averaging on tangential squares of
side $g$ and the norm uses area measure. Allow a product layer of half-width
$H=o(g)$ in time. For a given tangential position the held layer includes
$|x|\ge g$ and can also include the entire crossing at that position, as in
a front made of filled cells. Use the flat lattice symbol and the scaling
of `lem-cap-transfer`, with $1\ll g\ll s$, $e_B/s\to0$ and
$\sqrt{\log(s/g)}\,e_B/s\to0$. In the polynomial window these conditions
hold for $s\ge k e_B$ with $X\ge c k^{1/4}$. The following is the directional
cutoff estimate for an outer solution of unit energy. No lower bound on the
size of the joined part of the row is needed. A field on a disconnected
held set must include the relative constant in the choice of its two
primitives, as specified by the transport variable.

*The quantity controlled by the penalty.* Write $h=1/s$, $e=g/s$, $a=H/s$,
$\beta=e_B/s$, and $p$ for the tangential coordinates. Use a Coulomb
representative $A_s$ as in `lem-flat-transfer`. The bound on its scaled
first differences and fourth norm follows from the curvature part alone.
Write $d_h\phi_s=A_s$ on the held graph. All estimates below are on fixed
tangential annuli in the transition of the cutoff, with slightly enlarged
annuli for trace bounds. Put
$$
 J(t,p)=\phi_s(e,t,p)-\phi_s(-e,t,p),\qquad
 \theta(p)=\int_{-e}^e A_{s,x}(x,0,p)\,dx-J(0,p).
$$
Use mesh sums for integrals along paths. A change of gauge cancels from
this difference. The trace bound at $t=0$ gives
$\|\int_{-e}^e A_{s,x}\,dx\|_2\le C\sqrt e$. The spatial gradients of
$\phi_s$ on each held side of this plane are uniformly bounded in second
norm. Their traces in **value** at the two edges, modulo constants, have
bounded $H^{1/2}$ seminorm. This follows from the ordinary trace estimate
on a half box, with constants independent of the shift of its face, or by
piecewise linear interpolation on the lattice. In the latter case the
piecewise constant and linear boundary values differ in second norm by
at most $C\sqrt h$ times the bulk first difference norm, by summing over
the boundary edges. Fractional Poincaré on the tangential cells gives
$\|J(0)-\Pi_e J(0)\|_2\le C\sqrt e$. The positive term controls
$\|\Pi_e\theta\|_2\le\beta$. Consequently
$$
          \|J(0)\|_2+\|\theta\|_2\le C(\sqrt e+\beta).
                                                        \tag{SL}
$$
In particular $\sqrt{\log(1/e)}\,J(0)\to0$ in second norm. This is the
jump that could survive in `lem-cap-transfer`. The half-row primitives
now agree in the limit, and odd reflection of tangential curvature gives
the full-row bound $C L_0^{-2}$ on a fixed inner cube for an outer solution
at radius $L_0$. Indeed variations off the row do not change the added
energy, and the glued primitive gives zero tangential curvature on the row.

*Extension at the crossing.* On the held parts use the true primitives.
In the strip $|x|<e$, $|t|\le a$ set
$$
 P(x,t,p)=\phi_s(-e,t,p)+\int_{-e}^x A_{s,x}(v,t,p)\,dv
   -\frac{x+e}{2e}
        \left(\int_{-e}^e A_{s,x}(v,t,p)\,dv-J(t,p)\right).
$$
On each filled crossing this agrees identically with the prescribed
primitive. Thus the construction does not interpolate across two incompatible
held values. Use the formula where the whole transverse segment lies in the
prescribed annulus. Only this part of the strip is needed for the transition.
Away from the strip use the separate face extensions of `lem-flat-transfer`.

Here are details of the extension bound. At a face $t=\pm a$, the same
trace bounds hold as at zero. The edge values differ from their values at
zero by $O(a^{1/4})$ in second norm, by normal integration in the held
portion and the one-dimensional trace inequality in $x$. Thus the face jump
is $O(\sqrt e+\beta+a^{1/4})$. First extend the two traces from their own
sides by reflection in $x=\pm e$ and blend them on $|x|<e$ using a fixed
smooth step in $x/e$. The resulting face values converge strongly in
$H^{1/2}$ to their common limiting trace on the row. To verify this,
subtract a smooth common approximation before reflection. Each separate
residual tends to zero in $H^1$ up to the approximation error, by strong
trace convergence of $A_s$ on the time faces. The only extra cost of
blending in the squared $H^{1/2}$ seminorm is bounded by
$$
 C\int\frac{|P_+(x,p)-P_-(x,p)|^2}{e+|x|}\,dx\,dp
 \le C\log(1/e)\|J(\pm a)\|_2^2+
       C\sum_\pm\|\partial_x P_\pm\|_2^2 .
$$
Here $P_\pm$ are the reflected residuals. The first bound follows by
integrating the squared difference of the step against the fractional
kernel, the second by integration in $x$ from the two faces. The smooth
approximation contributes $O(e)$ to the jump. First take the mesh limit,
then remove the approximation. The logarithmic term goes to zero by (SL).

For the difference between the exact strip formula and the blend, extend
by zero in $x$ outside the strip. The part from the edge values and the
blend has $L^2$ norm at most $C\sqrt e\,(\|J(\pm a)\|_2+\sqrt e)$ and
$x$ derivative norm at most $C(1+\|J(\pm a)\|_2/\sqrt e)$, using cancellation
of the values at the ends. Interpolation gives vanishing half derivative
in $x$. Its tangential half derivative is $O(\sqrt e)$ by the trace
bounds on the edge values and integration over the strip. The integrated
$A_{s,x}$ term with its linear endpoint correction has $L^2$ norm $O(e)$,
$x$ derivative norm $O(1)$ and tangential half derivative $O(e)$ by
the trace bound for $A_s$. These directional bounds control the isotropic
half derivative by the Fourier inequality $|(\xi_x,\xi_p)|\le|\xi_x|+|\xi_p|$.
Thus the exact traces have the same strong limit.

Inside the thin layer the $x$ derivative of the strip formula costs in
squared norm at most
$C\|A_s\|_{2,{\rm layer}}^2+C(a/e)\sup_{|t|\le a}\|J(t)\|_2^2=o(1)$.
The other derivatives cost at most $Ce$ times the squared trace norms of
$A_s$ on the edge planes $x=\pm e$ plus $Ce^2\|\nabla_h A_s\|_2^2$.
For a single time slice only the face calculation is needed. Extend off
the layer by the $H^{1/2}$ trace right inverse applied to the residual from
the desired limiting primitive $\Phi$ of `lem-flat-transfer`. On the mesh
one can use tangential Fourier extension with multiplier
$\exp(-|t|\sqrt{1+|\widehat d_h|^2})$, where $\widehat d_h$ is the first
difference symbol. Summing its geometric series bounds the extension in
$H^1$ by the discrete half norm. Apply this on rectangular patches after
fixed cutoffs. The discrete face estimates above follow equally by the
difference norms, or interpolation on cubes of side $h$. This constructs
the strong extension on the transition, including any filled crossings.

*Stationarity and averaging.* Choose the cutoff $\chi$ independent of the
transverse coordinates near the opening, interpolating to the ordinary
cutoff away from it. On the crossing the transport of $B_s(\chi)$ is
$\chi(p)\theta(p)$, and similarly for $\chi^2$. Indeed $d_h\chi$ vanishes
on the normal path and the held primitive is multiplied by $\chi$.
The mass contribution to the difference of pairings in `lem-flat-transfer` is
$$
  \beta^{-2}\big(\|\Pi_e(\chi\theta)\|_2^2
          -\langle\Pi_e\theta,\Pi_e(\chi^2\theta)\rangle\big)=o(1).
$$
To see this replace $\chi$ in each cell by a constant there. The two main
terms cancel and the error is bounded by
$C(e\|\theta\|_2/\beta+(e\|\theta\|_2/\beta)^2)$ on the transition, by
(SL) and $e/\beta=g/e_B=O(X^{-1/2})$. Away from the transition the
cancellation is exact. The remaining square is the ordinary Maxwell square
of `lem-flat-transfer`, bounded by $C L_0^{-4}$, with no extra jump term.
This proves the one-step norm bound $C L_0^{-2}+o(1)$ in the indicated flat
geometry. The iteration gives each exponent below two where these estimates
hold uniformly. It does not transfer the estimate to all the conditioned
graded coordinates without checking their free operators.

*Mode count at the gap.* In the proposed grouping into cells of side $e_0$,
a dimension loss $k^D$ in the squared Hilbert-Schmidt estimate can be paid by
$(e_0/r)^{2s-2}$ only if $(2s-2)\log_k(r/e_0)>D$ with slack. The exponent
$D$ must be fixed before increasing this separation. For example, a count
which includes all fine coordinates along an $e_0$ square already charges
at least $(e_0/a_m)^2$ whenever the entire square is retained at level $m$.
With $a_m=b^{-M}g$ this involves $M$, chosen **after** the upper radius
exponent in the cover estimate. It cannot be absorbed simply by declaring
the region polynomial. A bound on the effective rank, or a count retaining
the separate heights of the fine cells, is needed for that application.

*Relation to the earlier noisy averages.* The partition in
`lem-measured-penalty` now has a quantitative price under the Wilson
law and a comparison with the fine crossing form. Its coefficient
$\mu/g^2$ can still be smaller than the nonlinear coefficient
$V/g^2$. The comparison alone does not yield `lem-density`.

## Second route: towards `est-S`

### Averages from a reached field

Let $q\ge C_2l$, and let $A_{q,l}$ be the output at scale $a_l$ of the averaging rule of `q-global`,
started from the zero level of $V_q$ in the adjoint form. $W_l^0$ uses the same rule from $q$ to $l$,
started from the averages of $X_0$ at scale $a_q$.

<a id="est-G"></a>**Estimate `est-G` (open).** Off an event of probability $a_l^{C_3}$, with $C_3$ as large as
desired for $C_2$ large, $W_l^0$ and $A_{q,l}$ agree on all links of the box, up to site rotations and an
error $a_l^{C_3}$.

The inputs at $q$ agree up to an error of the size of the fluctuations, by
[the spatial reconstruction](../Archive/06-Spatial-reconstruction/YM4_Spatial_Proxy.md). In a jump of ratio
$b$ the
difference is multiplied by an averaging matrix of second row norm $b^{-1/2}$. The proof of `q-global` does not
apply directly. There the difference lives near the sphere, on $b^2$ links with weights $b^{-2}$. Small boxes
can be
estimated one by one. Here it lives on all $b^3$ links, and the sum over small boxes loses a factor $b$.
Instead one has to
use cubes of side comparable with their distance from the excluded point. There are $O(\log b)$ of them, and
in each
the cancellation of the full sum is available. This has to be written out.

Let $\widetilde Z=A_{q,l}+K^{-1/2}\zeta$ with $K=X_l^{3/4}$ and Gaussian $\zeta$, after Haar rotations at the
sites. This noise is larger than the fluctuations, which is allowed in `q-global` and `est-G`. Let the tube
have width $g\asymp(\log l)^2a_l$, and let $\widetilde Z_{\rm t}$ be the readings in the tube of width $2g$.

<a id="est-A3"></a>**Estimate `est-A3` (open).** For gauge invariant $\psi(W)$ with $|\psi|\le1$,
$$
  \mathbb E\operatorname{Var}(\psi\mid\widetilde Z_{\rm t},S_g)
     \le a_l^{-1+2\delta}\sum_e\mathbb E|\nabla_e\psi|^2+o(1).
$$

<a id="prop-A3"></a>**Proposition `prop-A3`.** `est-G`, `est-A3` and the quoted results imply (H1').

*Proof.* As in `thm-main`, $f$ is within $o(1)$ of a bounded function of $(\widetilde Z_{\rm t},S_g)$. By
`est-G` replace $A_{q,l}$ by $W_l^0$ in the readings, and by `q-global` compute these from $S_{g_k}$ with
$g_k<g$. $\square$

### A route to `est-A3`

Let $V^{(0)}$ be the zero level of $V_l$ in the frames of $A_{q,l}$, and $e=A_{q,l}-V^{(0)}$. By
[the spatial reconstruction](../Archive/06-Spatial-reconstruction/YM4_Spatial_Proxy.md)
$\|e_x\|_p\le C_pl^\epsilon X_l^{-1/2}$. Let $\widetilde V_{\rm t}=V^{(0)}+K^{-1/2}\zeta$ in the tube.

<a id="step-A"></a>**Step `step-A` (open).** Prove `est-A3` with $\widetilde V_{\rm t}$ in place of
$\widetilde Z_{\rm t}$, with a constant that is a power of $l$.

The layer $W$ is thicker than $X_l^{1/4}$ levels, so its action is not convex by itself. Use coarser fields
as auxiliary conditions. Let $b=L^r\asymp l^\theta$ with small $\theta$, and $l_j=l-jr$ for $0\le j\le J$,
with $J$ bounded and $b^J\ge l^{35}$. So the layer $W$ is thinner than one level of $V_{l_J}$. Compute the
variance of $\psi$ from $j=J$ down to $j=0$.

* For $j<J$ the variable is $V_{l_j}$ near $W$, given the coarser fields. Their averages over blocks of side
  $b$ are held at every distance from time zero. So the action is convex on regular fields, by `q-reverse`.
* For $j=J$ the variable is $V_{l_J}$ on $O(\log l)$ of its own levels, restricted by the data. In the tube
  the reading is explicit in $V_l$. Outside the tube the data are $S_g$. They do not determine $V^{(0)}$,
  which is also an average over a time of order $a_l$. Their likelihood enters, so this needs
  [`est-L`](#est-L).
* The gradient of the predictor from one step to the next is controlled by `lem-energy`.

<a id="open-A"></a>*Open in `step-A` (`open-A`).* `est-L`; the likelihood of the data in the steps $j<J$; bad
clusters at random positions, the bounded chart, and terms of the action that connect the balls in
`lem-clusters`.

<a id="step-B"></a>**Step `step-B`.** Replace $\widetilde V_{\rm t}$ by $\widetilde Z_{\rm t}$. Use
`lem-interpolate` with $U=V^{(0)}$,
conditionally on $S_g$. Let $\Lambda$ bound $\operatorname{Cov}(U+te\mid Z_t,S_g)$ and
$\operatorname{Cov}(e\mid Z_t,S_g)$ in norm, off an event of
probability $a_l^{C_1}$. Both variables are bounded, and there are at most $a_l^{-C}$ links. So
$$
  D(1)\le e^{2K\Lambda}\big(D(0)+a_l^{C_1-C}\big).
$$
By `step-A`, $D(0)\le a_l^{1-2\delta}$. So it is enough that $K\Lambda\le cl$ with a small $c$, for a
prescribed large $C_1$. Since
$K=X_l^{3/4}$, a power of $\log l$ is allowed for $\Lambda$. This is `est-cov`.

<a id="est-cov"></a>**Estimate `est-cov` (follows from `est-P`).** For every $C_1$ there is $C_2$ such that in
the tube, for $0\le t\le1$, off an event of
probability $a_l^{C_1}$, both covariances have norm at most $(\log l)^{C_2}$.

### Decay of the covariance

<a id="lem-double"></a>**Lemma `lem-double`.** Let $\mathcal D$ be data. Let $\phi_x,\phi_y$ be bounded
functions of the fields in two disjoint balls $B_x,B_y$,
and let these fields be independent given $\mathcal D$ and the field $\Sigma$ outside the balls. Then
$$
  |\operatorname{Cov}(\phi_x,\phi_y\mid\mathcal D)|\le v_xv_y,\qquad
  v_x^2=\mathbb E\big[\,|\mathbb E[\phi_x\mid\mathcal D,\Sigma]-\mathbb E[\phi_x\mid\mathcal
  D]|^2\,\big|\,\mathcal D\big].
$$

*Proof.* The conditional covariance given $(\mathcal D,\Sigma)$ vanishes. So the left side is the covariance
of the two conditional means.
$\square$

So the influence of the exterior on $\phi_x$ and on $\phi_y$ both count. If each decays like $r^{-\kappa}$,
the covariance decays like $r^{-2\kappa}$.

Take the surfaces at radii $r_i=B^ir_0\le a_l^{-1+\alpha}$ about a point of the tube, in units of $a_l$. Here
$B$ is a large fixed number, $r_0=(\log l)^C$ and $\alpha>0$ is small. The data $C_i$ are the readings and
the links of $S_g$ between the surfaces. The restriction on the radii is needed. At a physical radius the
coupling is of order one, and bad rings are not rare.

<a id="est-P"></a>**Estimate `est-P` with exponent $\kappa>1$ (open).** Call a ring good if
$|w_i-1|\le B^{-\kappa}$. For every small $\alpha>0$ there is $c>0$ such that for every set of $n$ of these
rings and for two copies as in `lem-chain`, the probability that in each of these rings one of the four ratios
in $A_i,B_i$ is not good is at most $a_l^{cn}$.

<a id="lem-decay"></a>**Lemma `lem-decay`.** `est-P` with an exponent $\kappa>1$ implies `est-cov`.

*Proof.* Let $1<\kappa'<\kappa$, and take $B$ so large that $\sigma_i\le CB^{-\kappa}\le B^{-\kappa'}$ on
good rings. There are at most $Cl$ rings. So more than $N$ rings are bad with probability at most
$(Cl)^Na_l^{cN}$. Choose the number $N$ large, depending on $C_1$ and $c$. By Markov's inequality, off an
event of probability $a_l^{2C_1}$, the conditional probability of more than $N$ bad rings given $\mathcal D$
is at most $a_l^{2C_1}$. With `lem-chain`, for all points $x$ of the tube and all $r\le a_l^{-1+\alpha}$,
$$
  v_x^2\le CB^{2\kappa'(N+2)}(r/r_0)^{-2\kappa'}+4a_l^{2C_1}.
$$
Use `lem-double` with balls of radius $|x-y|/3$. The covariance at distance $r$ is at most
$(\log l)^Cr^{-2\kappa'}+Ca_l^{C_1}$. The tube has width $(\log l)^2$, so it has at most $(\log l)^Cr\,dr$
links at distance between $r$ and $r+dr$. Since $2\kappa'>2$, the row sums up to distance $a_l^{-1+\alpha}$
are at most $(\log l)^C$. At larger distances use the bound for $r=a_l^{-1+\alpha}$. The tube has at most
$(\log l)^Ca_l^{-2}$ links, so they contribute at most $(\log l)^Ca_l^{2\kappa'(1-\alpha)-2}$. This tends to
zero if $\kappa'(1-\alpha)>1$. $\square$

<a id="open-P"></a>**Open in `est-P` (`open-P`).**

1. `est-form`, which gives the decay for typical fields by `lem-ring`.
2. *The probability of bad rings.* The archive uses ratios $b=l^{\delta'}$ and calls a field good if it is of
   the size $(\log l)^CX_l^{-1/2}$ of the fluctuations. Its bad events have
   probability $l^{-q}$ for every $q$. This is not enough here. For $N$ bad rings it gives only $l^{-qN}$, so
  more than $cl/\log l$ rings would have to be allowed. Good rings have to be defined with a
   small *fixed* bound for the curvature at the scale of the ring. By the estimate in `p-bad`, violations then
  have probability $e^{-cX_l}$. This is $a_l^{c'}$ by the sharp law. The
   decay has to be proved for all such fields.

## Data on finer scales

Let $S_i$ be the action of $V_i$, $O$ data on the row on finer scales, and $T_i=-\log P(O\mid V_i)$. Let $q_i$
be the flat form at level $i$.

<a id="est-L"></a>**Estimate `est-L` (open).** Let $V_i$ be regular in a layer about time zero, and $O=S_g$ or
$O=(S_g,\widetilde Z_{\rm t})$. Let the data be typical on finer scales: at mesh $a_j$, $j>i$, the irregular
cells near the row have density at most $a_j^c$ in every box of side $a_i$. Then $S_i''+T_i''\ge cX_iq_i$. Here
$c$ may be as small as a small negative power of $l$.

One cannot ask for data that are regular on all finer scales. A cell of side $a_i$ of the row contains
$(a_i/a_j)^3$ cells of side $a_j$, and a fraction $a_j^c$ of them is irregular. For small $c$ this number is
large. It should be harmless. A variation of size one at scale $a_i$ vanishes on the row, so it has size
$a_j/a_i$ in such a cell. A cell then changes the quadratic form by at most $C(a_j/a_i)^4$ relative to
$X_iq_i$, up to powers of $j$. All irregular cells at mesh $a_j$ together contribute $C(a_j/a_i)a_j^c$, which is
summable in $j$.

The estimate is used in `step-A`. With `q-reverse` it would also help with `est-form` on regular fields.

*Small ratios.* If the data are finer than $V_i$ by a ratio at most $K^{\epsilon_0}$, `est-L` is `q-pinned`,
since holding more variables increases the minimised form.

*Large ratios.* Split $S_i+T_i=X\mathcal A+E_i$. Here $\mathcal A$ is the minimum of the classical action over
the finer fields with $V_i$ and $O$ held.

* *The classical part.* A variation vanishes on the held part of the row. If the minimiser satisfies
  $|F|\le C\rho d^{-2}$ with $\rho\le X^{-1/2}(\log l)^C$, then by `lem-hardy` its second variation is within a
  relative error $C\rho$ of the flat one, for all ratios at once. In the tube replace $\rho$ by
  $\rho(g/a_l)^2$, which is still small.
* *The remainder.* The part due to the data is gauge invariant under joint transformations of $V_i$ and $O$.
  The lowest terms are $\operatorname{tr}F_V^2$ and $\operatorname{tr}(F_OF_V)$. They have dimension four on a
  three-dimensional row, so they are irrelevant and get a factor $b^{-1}$ in a jump of ratio $b$.

<a id="lem-contract"></a>**Lemma `lem-contract`.** Let $T_x$ be a local gauge invariant function of the fine
field
$\Lambda(V,\xi)$, where the law of $\xi$ does not depend on $V$. Let $V\mapsto\Lambda(V,\xi)$ be analytic and
gauge covariant, and $|T_x|\le\tau$ for all complex $V$ of curvature at most $\theta_0$ near $x$. Then
$G_x(V)=\mathbb E_\xi T_x(\Lambda(V,\xi))$ satisfies, for $V$ of curvature at most $\theta\le\theta_0/2$,
$$
  |G_x(V)-G_x(1)|\le C\tau(\theta/\theta_0)^2 .
$$

*Proof.* $G_x$ is bounded by $\tau$, analytic, and a function of the rooted plaquette logarithms that is
invariant under a common adjoint rotation. The adjoint representation of a simple group has no invariant
vector, so the linear term at zero curvature vanishes. Apply the Schwarz lemma. $\square$

If $\Lambda$ maps curvature $\theta$ to curvature $Cb^{-2}\theta$, one can take $\theta_0=cb^2\zeta$ on a fine
domain $|F|\le\zeta$. For $\theta=\zeta$ the sum over $b^3$ cells near the row is then at most $C\tau b^{-1}$.

<a id="open-L"></a>**Open in `est-L` (`open-L`).**

1. The minimiser with data held on the row: the bound $|F|\le C\rho d^{-2}$, and an analytic lift with
   constants independent of the number of finer scales. Core treats
   [sequences of domains](../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L465 "sec:sequences")
   (`sec:sequences`), with
   [bounds of the operators](../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L2170 "thm:propagators")
   (`thm:propagators`) that do not depend on the number of layers. There the averages on each layer are
   held, not only data on the row.
2. The gauge for a variation that vanishes on the held part, at the edge of the tube.
3. The iteration of `lem-contract`: the dependence of the law of $\xi$ on $V$, the higher cumulants, data
   that are not flat, and the kernel at the edge of the tube.
4. Irregular cells.

## Are the open statements plausible?

These are checks in the free field and by scaling. They are not proofs.

<a id="chk-S"></a>*`est-S` (`chk-S`).* The critical variable is the relative gauge rotation $\varphi(x)$ of
the two sides of the
sphere. The data $S_g$ are given up to separate gauges, so they do not contain it. Take a mode of $\varphi$ of
physical
wavelength, and a function $\psi$ of its amplitude. Then $\sum_e|\nabla_e\psi|^2$ is of order $a_l^2$ times
the square of the derivative
of $\psi$. So `est-S` requires that the variance of the amplitude is at most $a_l^{1+2\delta}$.

* If the data end at mesh about $a_l$, the action alone gives a variance of order $1/(lX_l)$. This is much too
  large. In an abelian theory `est-S`
  would be false for such $g$.
* In a non-abelian theory the curvatures on the two sides determine $\varphi$ locally, with an error of order
  one in every cell of side $g$. The
  cells are nearly independent, so the variance is of order $g^2$. This is enough for $g\le(\log l)^Ca_l$. The
  bridge in `q-global` uses this.
* For very small $g$ the action would be enough by scaling. Its stiffness for $\varphi$ is the sum of $X_j$
  over all
  scales between $g$ and the wavelength, and this diverges for $g\to0$. But this gives no shortcut. Let $l$ be
  fixed and
  $g\to0$. Then `est-S` contains the statement that the conditional law of the field $W$ given $X_0$ is a
  function of the $S_g$, $g>0$. By `q-recovery` this statement alone gives (H1'), without a Poincaré
  inequality.
  It is the tail statement (T) of
  [the sphere note](YM4_Sphere_Localisation.md#observables-far-from-the-sphere-are-enough). The divergent stiffness is
  (F1) and (F2) there. That route stops at (S), the same stiffness for the conditional *law* of the frames
  instead of the classical action.

*`est-P`.* In the free field with the row held, the slowest mode is a constant electric field. It gives the
exponent $2$. The rotation
$\varphi$ alone would have no power decay, so the readings in the tube are necessary. For curvature below a
small fixed bound at the scale of the ring,
the exponent should change by a small amount only. The probability $a_l^c$ agrees with the cost $X_i\ge
c\alpha l$ of a violation.

*`est-form`.* By the counts in `open-form`. *`est-mass`.* See there.

*`est-L`.* The curvature near the row at distance $d$ is of order $X_j^{-1/2}d^{-2}$ for $d\asymp a_j$, up to
logarithms. `lem-hardy` controls it. The
irregular cells are discussed at the estimate.

*`est-G`, `q-global`.* The error decreases by a power in every jump, and exceptional jumps are rare. For
`est-G` this needs the change described there.

*`q-loops`.* It says that bounded local readings are limits of functions of loops in the same region. This is
expected, since the loops
separate the gauge orbits of the lattice field. A problem could only come from readings that become singular
in the limit. The part $CY$ removes these.

## Choice of parameters

* $b=l^\theta$ with small $\theta$. The layer has $m=\lceil l^{34}\rceil$ levels on each side.
* Reading strength $K=X_l^{3/4}$. It dominates the curvature term of the Hessian, which is of order
  $X_l^{1/2}$ up to logarithms, and is weaker than the action.
* Buffers of radius $l^\epsilon$ with $\epsilon>2\theta$ where averages over $b$ are held. Where only the
  reading restricts the field, the radius has to exceed $X_l^{1/4}$.
* Tube width $g\asymp(\log l)^2a_l$. It has to exceed the range $C_q(\log l)a_l$ of the averaging steps, and
  `lem-hardy` needs $g\le X_l^{1/5}a_l$.

## Discarded routes

* *Very small gap $g(l)$ in `est-S`, to avoid the averages.* Plausible, but it is the older route through the
  stiffness of the frames, with the same open step (S). See `chk-S`.
* *Decoupling of past and future across a thin layer.* Not needed. `q-recovery` holds for a thick layer centred
  at time zero, and `step-A` treats its thickness with coarser fields.

* *Quick recovery of an irregular field inside a ball.* False for arbitrary boundary fields, since constant
  curvature persists. Not needed, because `q-paths` counts irregular rings instead.
* *Decay of the covariance with an exponent above 2 from one side.* Not needed. `lem-double` uses both sides,
  so an
  exponent above 1 is enough.
* *A bound for the gradient of the predictor in `step-B` and a Taylor expansion.* It used a bound under the
  law of $\widetilde V$ for the law of $\widetilde Z$. Replaced by `lem-interpolate`.
* *The decay with a weak report at every position*
  ([source](../Archive/03-Conditional-prediction/YM4_Weak_Local_Observations.md)). Its hypothesis is not
  verified for the averages, because a single reading is not close to a fixed reference in a local frame.
* *Reading `est-P` for a box on the row from `q-decay`.* The velocities would move reached links next to
  observed links of $S_g$. Replaced by `est-form`.
* *Derivatives of $\mathbb E[A_{q,l}\mid V_j]$ by a recursion over the scales.* Not proved to be false.
  Superseded by `lem-interpolate`.
* *Criteria that restate (H1').* For example a bound for the correlation of $X_0$ with a later row, given the
  averages and the sides.
* *Independence of the two ends of a thin layer at the row, given the field above it, followed by a cluster
  expansion.* The expansion diverges with the
  cutoff. Replaced by `lem-density`, which uses sums of squares.
* *Revealing a ring piece by piece.* At the tube the pieces show the relative rotation too well. Not needed,
  since `lem-density`
  treats a surface as a whole.
