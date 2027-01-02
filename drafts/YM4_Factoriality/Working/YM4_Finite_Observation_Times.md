# Recovering the physical row with a polynomial number of observation times

Use [the finite box entropy proof](YM4_Compact_Row_Entropy.md), including the selected limits, and the hypotheses of the [measured Wilson comparison](../Archive/02-Reconstruction/YM4_Measured_RG.md). Work in any of its groups on the same joint limits. The scalar measurements here are the physical multipliers of that comparison, in particular under its shape and contact hypotheses. Keep $R>0$ prescribed. Put $a_i=uL^{-i}$, $m_i=\lceil(1+\log i)^6\rceil$ and $H_i=i^{240}$. The following result uses an absolute constant $C$ in the observation bounds for a fixed choice of the construction.

For a bounded compact packet $F$ of fixed positive clearance, take its column $v$ and fix a sufficiently large finite $P$ as in (16) of the entropy proof. There are tables $B_i$ with the packet supremum bound such that
$$
                         \|B_i-V_0 v\|_2^2\le C_F H_i a_i .        \tag{1}
$$
The spatial enclosure has radius at most $C L^{Pi}$. The positions are strictly in the two spatial regions at distance at least $c m_i a_i$ from the sphere. All times are in $[-C H_i a_i,C H_i a_i]$, on a mesh with at most $C i^C$ distinct times, independently of how many spatial positions are used. One can also take all times strictly on one side of zero by translation, increasing $C_F$. The proof permits a common finite schedule for a fixed finite set of packets. By bounded approximation and contraction the vanishing norm assertion applies on the whole physical space without the rate. In contrast with an unrestricted further observation index at fixed $i$, the measurement index used below is $k=i+O(\log i)$.

There are two probability comparisons needed for the growing spatial enclosure. We give their details. All auxiliary seed averages are taken before using a table at the physical level. $\mathcal O$ in these comparisons can include a fixed compact packet with a positive time separation, on either side. It suffices to take such packets, including arbitrary functions of all their microscopic links. At each $i$ the cutoff and all outer Wilson limits are taken first.

## Enlarging the measured display

Use the coupling of (4) of the measured comparison at index $k$. Its forward rules can be run throughout a rectangular region of diameter $\le e^{C_0 k}$ in grid units with fixed $C_0$, using the truncations at radius $l^2$ in each level $l\ge k$. Include in the region the spatial bases and time supports below with spare margins. There is no assumption of regularity on the whole rectangle. For the truncated forward path write $V_k^{\rm old}$ for the true-rule output, and $V_k=g^{-1}\cdot V_k^{\rm old}$ as in that comparison, with independent Haar site rotations on the region. The display $D$ uses just the prescribed measured positions. Write $Y$ for the reached links of a simply connected finite subcomplex with the $k^{420}$ margin to the display boundary. One may use a disjoint pair of simply connected components, with both margins available. Then a kernel with input $D$ alone can produce $Y'$ with
$$
     \|\mathcal L_\nu(Y',\mathcal O)
                    -\mathcal L_\nu(V_k|_Y,\mathcal O)\|_{\rm TV}
                             \le C e^{-c k^{5/4}}.                 \tag{2}
$$
Here the first law draws the display by its measurement prescription. Constants after reducing $c$ are independent of the number of labels. It matters that the pressure comparison be applied on a **fixed physical size around one position**, before summing the positions. A single chessboard cost for the large rectangle would not give (2).

Use the sequence of quotient links followed by based plaquette products of (7) of the measured comparison. Consider the next position $z$. Take a small fixed physical cube about it disjoint in time from $\mathcal O$. The value $I$ being added, the display positions and earlier pins within this cube are called the local list, with $I$ excluded from the conditioning portion $A$. One may take the cube of half-width $r_0$ much smaller than the time separation, with all dependency margins in a slightly larger cube. Use as the sampling rule for this step the conditional law of $I$ given $A$ in a fixed unselected comparison cube, using the independent reverse inputs there in the model of (4). Take its geometry and grid phases with the $z$ occurrence in the designated cell. Use arbitrary probability versions on exceptional values. The estimate we need is on the signed pairing
$$
                 G(I,A,B)-\int G(y,A,B)\,K_z(A,dy),\qquad |G|\le1, \tag{3}
$$
where $B$ includes all remaining display positions, earlier pins and $\mathcal O$. This estimate requires a **joint** comparison. A one-position discrepancy of the two unconditional laws does not suffice.

On the comparison cube the exchange of the measured proof gives the bound $C e^{-c k^{5/4}}$ for the expectation of (3) with $B$ allowed to be **any far arguments**, including the raw microscopic inputs and the forward random numbers farther than $r_0/2$ from the chosen position. Here are the points in this extension.

* The exchange in two conditional draws given $A$ uses cuts within $O(k^{418}a_k)$ of $z$. The recombination and log estimates use the full display in the $k^{420}$ neighbourhood of $z$, and earlier pins exactly as given. They do not require that all displayed labels elsewhere in the region be held. Every additional pin reading the cuts is included in $A$. Other local pins use only unchanged variables outside the exchange or, when on its inside, are preserved as in the original proof. The proof with the expectation of (3) pairs $I$ in the first sample with its $B$, then exchanges $I$ for that in the second sample, leaving the former $B$ fixed.
* In the reverse model the far microscopic variables only use far reached arguments and independent inputs. To keep the original forward random numbers there too, use the local seed disintegration of [the spherical comparison](../Archive/02-Reconstruction/YM4_Reached_Spherical_Layer.md#recovering-the-randomness-in-the-region-of-overlap), now for the forward drawing rules. For a rule with arguments $x$, uniform seed $\xi$, and recorded output $y$, sample its seed conditional on $(x,y)$. Conditional on the whole recorded history these seed kernels are independent, by the original triangular integral. This gives exactly the old joint law and keeps the $O(k^{64}a_k)$ reach in the truncated rules. It includes seeds needed for the coupling to the observed variables. One may also simply keep the seeds of the measurement rule given the history. The change from the true law to truncated and reverse laws on the comparison cube costs $C e^{-c k^{3/2}}$. Use the seed disintegration of the **truncated** rule when appending its seeds, completing the kernel on unused arguments. The probability comparison before appending it is in total variation, so it pays this cost only once.

For the selected estimate first integrate in the original microscopic links and independent inputs outside a larger fixed box centred at $z$, with walls kept. The plaquette identity and product input law justify this reduction, including every label intersecting the walls. In detail retain the raw links and independent seeds in the box, say of half-width $4r_0$. Every label outside the local list which is a function of variables from both sides uses inside arguments only at distance at least $r_0/2$ from $z$. The conditional integral over all outside variables is the **same kernel** in both terms of (3), since $K_z$ is a function of $A$ and the added value does not occur among the input arguments of a remaining label. Thus $G$ may be replaced by an arbitrary bounded function of the first two arguments and these retained far data. Only dependence through the ordinary walls enters when integrating the exterior microscopic law. The selectors are outside the box after separation at fixed $i,k$.

Average the local seeds and apply [the selected cell inequality (2)](YM4_Sharp_Row.md#control-of-close-pairs) to the difference in (3) on this fixed box. Its designated occurrence in the comparison cube has exactly the local forward rules, by truncation, before passage to the reverse description. The other fifteen occurrences are functions of far data of bound at most two each. Absorb them into the far coefficient in (3). The sixteenth root therefore costs just a decrease of $c$. One can choose a common cell shape and constant for all $z$ by translation, using (11) of the entropy proof for the selected law. The finite number of lattice positions for each $i,k$ precedes this use of the selected limit. This proves the bound for (3), uniformly in the local and far tables. Equivalently the true conditional step given **all** previous labels and $\mathcal O$ differs in averaged variation from $K_z(A,\cdot)$ by at most this amount.

Use the chain rule, changing the last conditional first. Summation over $e^{O(k)}$ positions preserves (2). Given all the added labels the remaining link values are a single orbit of central site changes on each component, by the plaquette presentation of simple connectivity. The conditional distribution is uniform there even with the remote packet present. In the forward coupling this follows directly by changing $g$ at these sites by central elements, leaving the old history, display and remote inputs fixed. This proves (2). The actual forward law of the display given the microscopic input is the measured law by the site rotations in (4) of the measured proof. The marginal of $V_k|_Y$ jointly with the packet can be taken as that of the original reached links, to $O(e^{-c k^2})$. Indeed the independent rotations of the untruncated reached field can be lifted to microscopic site rotations on the observation neighbourhood disjoint from $\mathcal O$, and the truncated and full forward rules agree up to that variation cost on the requested positions. This last comparison uses collars and a sum of $e^{O(k)}$ local errors, not a comparison on the entire large input period.

## Passing through the opening only at the coarser index

Now take $k$ to be a finer reached index, with
$$
           i^{500}\le a_i/a_k\le C i^{500} .
$$
It is understood that the upper bound allows rounding to the residue. Let $Z$ be the entire time overlap of width $2\lceil i^{34}\rceil$ in **grid steps at $i$** on the spatial array used in the proof of (9) of the entropy calculation, translated to the origin of the packet. We will simulate $V_i|_Z$ jointly with the remote packet with error $C e^{-c i^{5/4}}$ in variation. Enlarge the spatial array to an enclosing ball with fixed extra margins including the whole comparison near radius $R$. The observation at $k$ uses the two compact banks in this enlargement with distances at least $m_i a_i$ from the sphere, through $|t|\le 3H_i a_i$. Use simply connected inner and outer subcomplexes as in the [joint row construction](../Archive/02-Reconstruction/YM4_Measured_RG.md#joint-observations-of-the-raw-rows). Their enlargements by $2 k^{425}a_k$ fit with distance at least $m_i a_i/2$ in the respective regions. Apply (2) to these complexes. In the rest of this proof we may use the true $V_k$ on the banks since the subsequent kernels require no further original data.

Run the display of [the spherical proof at $i$](../Archive/02-Reconstruction/YM4_Reached_Spherical_Layer.md#what-can-be-generated-from-the-original-banks) only from $k$ down to $i$. In the fixed comparison near $R$ use the indicated $4m_i$ opening and times through $H_i$ in units of $a_i$. Include also all needed positions farther out in the overlap $Z$. The short rules fit in the stated input, since their total reach is $O((1+\log i)^2a_i)$ near the opening, with ordinary reach $O(i^2 a_i)$ at distances greater than $i^{10}a_i$. All steps that can have strictly shortened radii are after the $k$ input. Indeed $C(1+\log i)^2(a_i/a_l)^{1/2}\ge l^2$ at and above $k$ for large $i$, by geometric growth. Thus the joint law in the fixed comparison calculation of that proof is unchanged up to $O(e^{-c i^2})$ by beginning with $V_k$ in place of its forward construction from the microscopic input. The joint comparison uses the true common history. Only the generation of the marginal display uses the two known portions of its input.

Write $D_0$ for the display in the fixed spherical comparison with spatial margin $4\eta$ outside $R$ as there. In the coupled experiment, with the common gauge choice of that calculation, let $Y_0$ be the target of (5) there, including all $V_i$ links through $R+\eta/2$ and through time $H_i a_i/4$. Sample $Y_0$ with the conditional kernel given $D_0$ from its fixed comparison model. Keep the displayed values at the other positions of $Z$. For the claim about $Z$ we only need to compare this sampling with the original $Y_0$ jointly with $D_0$, the farther displayed positions and $\mathcal O$.

In the comparison model the rest of $Z$ in $D_0$ is directly copied since $r(x)>2i^{10}a_i$ there. Positions beyond $D_0$ are direct copies with the same property. The latter are in the far spatial set of (5). A remote packet on the original microscopic lattice uses only far reached inputs and independent reverse seeds, with distance in time greater than $3H_i a_i$ for large $i$. These seeds are disjoint from the dependencies of $D_0$ and independent of its inputs given the reached field. Thus (5) applies jointly with the remote packet and any of these farther displayed values. For passage to the selected law use the argument for (3) with one fixed box enclosing $D_0,Y_0$ and a spare margin. One may include the displayed positions just outside $D_0$ up to the larger box in the comparison as direct copies. All remaining outside computations can be integrated with the ordinary boundary and the needed far seeds fixed. At the reduced exterior any needed forward inputs are obtained by the same seed disintegration. The spatial margin can be chosen in $|x|>R+2\eta$, and the time margins with fixed positive clearance to the central window. Hence the comparison-model independence just checked includes these far data. The extra Haar rotations in the spherical proof are supported inside its margins. They do not affect the target marginal jointly with $\mathcal O$, by the same gauge lifting as after (3). In particular the absolute central freedom in the first chart is not being conditioned on additional inner links.

This gives averaged variation error $C e^{-c i^{3/2}}$ for replacing $Y_0$ while using the direct copies in the whole remaining array. The forward truncations at those other positions cost at most $e^{O(i)}e^{-c i^2}$. At the site count $\exp(O(i^{6/5}))$ the same steps continue to apply, reducing $c$. Combining with (2) proves
$$
       \big\|\mathcal L_\nu(\widehat Z,\mathcal O)
              -\mathcal L_\nu(V_i|_Z,\mathcal O)\big\|_{\rm TV}
                                   \le C e^{-c i^{5/4}},           \tag{4}
$$
where the sampler reads only scalar physical observations in the two regions. Here bounds for the translated array are uniform over the placements used for the spatial average in the entropy argument.

## From the joint law to the prediction

In (9) of the entropy proof, for each translated placement, both second moments of the conditional means are bounded by the squared prediction norms of the original packets from the measured data plus the variation error in (4) and the forward comparison of those means. In detail use the bounded conditional means as predictors with the variational expression $2\operatorname{Re}\langle F,b\rangle-\|b\|^2$, apply (4) to the two terms, and integrate the new randomisation conditional on the measuring inputs. Jensen decreases the quadratic cost. At each fixed $i$ the table so obtained passes to the physical scalars by the equicontinuous smoothing argument after (8) in the measured comparison. Its inputs are finite in number at this stage. The conditional kernels may vary with cutoff and need no equicontinuity of their own.

Use a common spatial enlargement for all placements translated back to the origin, and include time reflections of the measurement list. All observations of the larger set are admissible for the upper bound by monotonicity. Their scales and grid phases can be kept the same, since the translations are by grid sites at $i$. If a fixed-grid offset is used for a local computation translate that offset along with the rule. The two conditional prediction norms are now equal by reversal. Hence (10) of the entropy calculation holds with these measurements as observation and error $O_F(a_i^2)$, taking $P$ sufficiently large. The upper bound using the full arc prediction at a time later than every measurement costs $O_F(H_i a_i)$ exactly as in (16) there. This proves (1).

The time offsets of the scalar inputs used to measure the display at $k$ are on grids down to $k+O(\log k)$ by the [time count of the measured comparison](../Archive/02-Reconstruction/YM4_Measured_RG.md#localisation-of-the-continuous-germs). The auxiliary path integrations are on individual time rows. In the common interval of length $O(H_i a_i)$ there are therefore at most $i^{C}$ distinct measurement times. This proves the schedule assertion even though the spatial array is growing. It removes the need to take an unspecified further resolution in (13) of the entropy proof. In this construction the duration still exceeds $m_i a_i$.

## Removing the terms that use no measurements close to the sphere

We can use the schedules above for the **unsmoothed** central column $a=(p-\omega(p))\Omega$ with $f=ja$. Write $f^+=\operatorname{Re} f$, $f^-=\operatorname{Im} f$. Use $h=h_i$ compatible, comparable to $a_i^{1/3}$. Use one forward table of (1) with all measurements in $[0,h]$ close to zero, and its reversed table close to $h$. Include both schedules, and choose $h$ on the grid of the measurements. Write $\mathcal B_i$ for all these data and $\mathcal E_i(g)$ for the data with the following restriction. Keep only measurements whose assigned spatial locations, including their support radii and time localisation allowances at the measuring instant, are at distance greater than $2g$ on their respective sides. This deletes at most a $3g$ neighbourhood if $g\ge h$, since the measurement supports have radius $o(h)$. Positions at large distances in the entire growing array are retained. For signs of temporal orientations use spatially measured rows, so reversal exchanges the two placements without changing the spatial support.

There is a constant $C_0$ such that, for $C_0 i h\le g\le R/10$, the following bounds hold for real bounded tables $D$ of $\mathcal E_i(g)$:
$$
 \begin{split}
  |\mathbb E D(f^+_0-f^+_h)|&\le C(h/g)^{3/2} \sqrt{q_g(a)}
                                     \|D\|_2^{1-\theta}\|D\|_\infty^\theta,\\
  |\mathbb E D(f^-_0+f^-_h)|&\le C(h/g) \sqrt{q_g(a)}
                                     \|D\|_2^{1-\theta}\|D\|_\infty^\theta,
 \quad 0<\theta\le C e^{-c g/h}.
                                                                    \tag{5}
 \end{split}
$$
Here $q_g(a)=\langle a,gH(1+g^2H^2)^{-1}a\rangle$. In particular we can apply (5) **after** projecting a table onto the exterior and interior retained observations together. We impose no continuity or rank restriction on that conditional table.

Here is the dependence on enclosure size in this use of the [odd-table bound (15)](../Archive/03-Conditional-prediction/YM4_Conditional_Rows.md#a-relative-bound-for-the-measured-real-increment) and [the two signs in (19)](../Archive/08-Currents-and-forces/YM4_Local_Current.md#prediction-of-the-original-unsmoothed-row-column). For spatial diameter $L_1\ge1$ the logarithm of the [incoming sum bound (10)](../Archive/10-Time-faces/YM4_Separated_Rows.md#the-estimate-on-arbitrary-incoming-vectors) at heat $s\le1$ can be taken $\le C(1+L_1)^{C} s^{-6}$. Indeed the spatial comparison lengths there can be chosen compatible of order $C(1+L_1)$ and the temporal cell of order $s$. The number of distinct shortened time levels is $O((1+L_1)/s)$. The axial and diagonal cuts have fixed count in space, with auxiliary volumes at most $C(1+L_1)^4$. The empty traces in the proof preceding (3) there use at most $C(1+L_1)^4 s^{-4}$ unit counts at the short spacing, each costing $O(1+|\log s|)$ in logarithm. This cost times the number of levels is bounded as asserted. For the selected interval bound the pressure spread on large ordinary volumes is bounded and the short-side comparison is the same one. The two selector end factors have the empty normalisation in the separation limit at every fixed geometry. Rounding to a larger compatible cube and taking the roots can also be bounded by the stated polynomial in $1+L_1$.

Use (15)–(18) of the local current calculation with the minimum spacing, so the quantity multiplying the harmonic measure of the short sides in the logarithmic bound is at most
$$
           C(1+L_1)^C \left(1+\sum_j u_j^{-6}\right)\le e^{C' i}
$$
by the schedule just proved. Here $u_j$ are the successive positive gaps after adjoining the reflected schedule. The polynomial time count and the common grid give $u_j\ge c a_i i^{-C}$. The factor $e^{-c g/h}$ absorbs this expense at the stated $C_0$. The circle argument and (17) of the odd-table proof then give (5) with constants independent of $i$. Both memberships of $p$ are used to cross the individual projections. The entropy argument alone would give no such estimate.

Take $v$ real from a bounded packet in (1). For $g=h^{2/3}$ let
$$
     D_i=B_i-\theta_h B_i,\qquad
     R_i=D_i-\mathbb E[D_i\mid\mathcal E_i(g)]
$$
where $\theta_h$ reverses the time argument about $h/2$. With $y_t=V_t v$ one has
$$
 \begin{split}
    \langle j^* f^+,Hv\rangle
      &=\lim_i\frac1{2h}\mathbb E[(f^+_0-f^+_h)R_i],\\
    \limsup_i \frac{\|R_i\|_2^2}{2h}
      &\le \|H^{1/2}v\|^2.                                      \tag{6}
 \end{split}
$$
Indeed (1) gives $\|D_i-(y_0-y_h)\|_2=o(h)$ for this choice of $h$, so $\|D_i\|_2=O_v(\sqrt h)$ by the heat Gram formula. In (5) use the conditional projection of $D_i$. Its second norm decreases and the supremum is bounded independently of $i$. The cost after division by $h$ is at most $C_v\sqrt{q_g(a)}=o(1)$ by dominated convergence. The full pairing converges by the generator limit on $v$. Thus only the contribution added by the specified neighbourhood can remain, with every earlier outcome from the growing array allowed. The estimate uses neither an energy domain for $p\Omega$ nor a convergence rate for its approximation.

For the imaginary column one has at the smaller width $g=C_0 i h$,
$$
       \lim_i\|\mathbb E[f^-_0\mid\mathcal E_i(g)]\|_2=0,\qquad
       \lim_i\mathbb E\big[(f^-_0+f^-_h)
               (B_i-\mathbb E[B_i\mid\mathcal E_i(g)])\big]
                     =2\mathbb E[f^-_0 y_0].                       \tag{7}
$$
For the first equality use (5) on bounded tables, giving first-norm convergence after applying translation continuity to $f^-$, and uniform integrability of the squares by Jensen applied to the fixed input after truncation. The second follows by (1). Statements (6) and (7) concern the **increase** in prediction when the other measurements are restored. They do not locate the resulting difference in the missing region alone.
