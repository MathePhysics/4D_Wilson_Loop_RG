# Reverse RG inside the separated Wilson time windows

Assume the hypotheses of [the two-window calculation](YM4_Delayed_Prediction.md#A-single-update-separated-in-time-from-its-target), including the selected limits, and use its earlier target $C$, first and last records $\mathscr S,\mathscr T$, and far record $\mathscr E$. The response of interest is the odd part of an update, followed by subtraction of its conditional mean given $\mathscr E$. Here the reverse RG can remove the finer random variables of the target even with all these records held. There is also a lower bound on what is transmitted before spatial subtraction.

## Local reverse sampling on the selected sequence

Take a reached index $r$ and $\rho=C r^{62}a_r$. Let $J$ be a deterministic set in a spatial box of diameter at most $\exp(C_0r)$ in a bounded time interval. In this statement keep the original microscopic data, including time links. Run the forward choices, drifts truncated at distance $j^2$ on each grid $j\ge r$, and normalised chord draws, with independent uniforms, through the $\rho$ neighbourhood of $J$. Use the rule of [the history comparison, (2)–(3)](YM4_History_RG.md#first-on-the-fixed-comparison-cube) in local charts of the lattice. It suffices to define the forward output where the full truncated dependence fits. Denote the reached links within $\rho/2$ of $J$ by $V$. There is a probability kernel $K$ from $V$ to a microscopic array on $J$ for which
$$
 \limsup_{\rm ordered}
 \|\mathcal L(U_J,V,O)-K(V,dU_J)\mathcal L(V,O)\|_{\rm TV}
                   \le C e^{-c r^{3/2}}.                          \tag{1}
$$
Here $O$ can retain the full original data at distance greater than $3\rho$ from $J$ in the compact experiment, with independent auxiliary randomness. At fixed $r$ take the spatial period and selector distances large enough for all regions. The constants may depend on $C_0$. There is no statement uniform over the values of $O$ or $V$.

We spell out the selected comparison since using one reflected cube around the entire growing spatial box would not give the indicated constants. Use [the one-step estimate (5) and its box sampling proof](YM4_Local_RG.md#a-comparison-of-conditional-probabilities-in-one-reverse-step). Choose nested domains for the reverse draws from $r$ to $K$, shrinking by $C_1 j^{60}a_j$ in a transition at $j$. For example take the neighbourhoods of $J$ of radii $\rho/2-\sum_{r\le l<j} C_1 l^{60}a_l$, summing over reached indices. The final domain still contains the $\rho/4$ neighbourhood for large $r$. Draw all boxes needed for the next domain including the choices, forest coordinates and independent restoration gauges. Use whole boxes, enlarging by a bounded number of mesh units to restore the required links. In ordering a step use the bounded colouring there. The kernel at a box $A$ uses the current output $V_j$ in $A^+$ and previous input pins there. Its coefficients are those on a fixed physical comparison cube centred around that placement with the compatible grid phase. Same-colour boxes are beyond its conditioning margin.

Here is the error comparison for one draw. Write $D_E$ for previous forest coordinates and selection uniforms at this step, and use $D_A$ for the draw. Restoration gauges can be included in these lists, since in the unselected comparison they are independent Haar variables in the forest disintegration. Equivalently draw them with their boxes. Pair the change of this one conditional with a bounded table of its value, all previous draws, all held outputs and $O$. Always use the true law of the preceding variables. Include in that law only the forward choices and reached inputs needed by the reverse chain, not the unobserved chord uniforms at the current box.

On the fixed comparison cube, the signed expectation costs $C e^{-c j^{3/2}}$ even with the following extra arguments. Retain the whole $V_j$, all previous pins, and all additional current input pins outside $A^+$, including gauges there. This is allowed in (5), since the local conditioning list stays unchanged. One can retain raw inputs and forward uniforms for this and finer steps farther than a fixed small physical distance $d_0$ from $A$. Indeed, for steps strictly finer than $j$ use the local reverse sampling of (10)–(11) from the current input grid. Its error for the earlier history is at most $C e^{-c j^{3/2}}$, by the stepwise chain proof. The far variables use only those extra far pins and independent draws. At a microscopic input the pins themselves suffice. To include the forward uniforms, disintegrate each truncated forward draw given its arguments and output as in [the finite schedule comparison (3)](YM4_Finite_Observation_Times.md#enlarging-the-measured-display). The resulting kernels for far uniforms still use only far data. At the current step their arguments are the far input pins and far output. On the fixed comparison cube changing to the truncated chain costs $C e^{-c j^{3/2}}$ for all levels from the microscopic input through $j$, by exponential drift matching, the chord comparison and the $\exp(O(l))$ count per finer level $l$. Make this comparison before appending the conditional uniforms, extending the latter arbitrarily on unused arguments. The finer reverse chain can be appended to the exact current conditional because, given the whole current input grid, its earlier history is independent of the current output and choices. All coarser forward uniforms are independent and may be used without restriction. This proves the enlarged signed estimate on the fixed cube.

For transfer to the selected experiment, centre a patch of half-width $4d_0$ about the box. Keep $V_j$ and previous pins in the inner patch of half-width $2d_0$, the raw data and uniforms from distance $d_0$ outwards, and the independent coarser uniforms. Use intersections with the stated domains. To compute any already held coarser output, one can use the current outputs where available and the truncated forward rules elsewhere. The entire domain of the current outputs has been held. Any missing current outputs needed beyond that domain can also be computed from far inputs, since $A^+$ fits inside the held domain with at least $c j^{60}a_j$ margin, much larger than the $O(j^2 a_j)$ truncated reach. If such missing outputs are within $2d_0$ of the box, **add** all the current outputs there to the local list before comparison. These are auxiliary arguments in the true expectation and require no additional assumption on the conditional kernel, as the comparison above held the entire $V_j$. All required local fields can be defined by running the truncated rules on a fixed enlargement with fresh uniforms. This also works if $O$ enters the fixed patch, because its distance from $A$ is at least $\rho$, much larger than $j^{60}a_j$.

More explicitly, for $O$ at distances smaller than $d_0$ one must retain the raw exterior from a smaller radius. Use as inner radius $d_*=\min(d_0,\rho/8)$ in the preceding far-pin argument and local list. All far-pin and uniform arguments still work since $d_*\gg j^{60}a_j$ uniformly for $j\ge r$. Keep the **outer comparison patch** at the fixed size $4d_0$. Include raw data in the annulus from $d_*$ to its boundary in the reduced table. This avoids a shrinking comparison period. Exterior functions crossing the boundary of the fixed patch use only far arguments there. Integrate everything outside the fixed patch with its microscopic plaquette walls retained. This gives the same bounded function of the local arguments and far data in both terms, by the microscopic Wilson conditional law and independence of uniforms. No conditional probability of a selected coarser field is replaced pointwise.

Apply [the selected cell bound (2)](YM4_Sharp_Row.md#control-of-close-pairs) to this signed difference on the fixed patch after averaging local uniforms. In the reflected product all other occurrences are bounded functions of far data relative to the designated box. Include them in the bounded table in the fixed-cube argument. The sixteenth root preserves the stated exponential rate after reducing $c$. This is the local transfer of the finite schedule proof with current input boxes as draws. The cell comparison constant is uniform in the placements inside the prescribed time range after selector separation. It is also uniform in $j$, since the outer comparison patch has fixed size. At finite cutoff the sum over positions is bounded by $\exp(Cj+C'r)$ per level. Change the last conditional first and use contraction for all later kernels. Summing through $K$ proves (1) with the ordered limits at fixed $r$. The gauge rotations of the forest are restored prior to reading any physical table. Kernels can be averaged under the joint gauge action on the input and output arrays by covariance and convexity of variation.

## Which part of the delayed update is small

Take $a=a_i$, $w=C i^{240}a$, $\ell\asymp i^{242}a$, $b\asymp i^{249}a$ and $h\asymp i^{-6}$, with the compatible roundings in the two-window proof. Choose $r$ on the reached sequence with $a_r\asymp i^{179}a$. Thus $r=i-O(\log i)$ and $\rho=O(i^{241}a)=o(\ell)$. The enlarged target region is disjoint from both observation windows, including the temporal margins needed for the measurements. Use (1) with $J$ enclosing the target window of $C$ and the prescribed growing spatial support. Put $W=\mathscr S\vee\mathscr T$, $Q=P_W-P_{\mathscr S}$, and on the joint space let
$$
                  Z(V)=\int C(u)\,K(V,du).
$$
The notation denotes a bounded family through the cutoff sequence. It can be averaged over the forward seeds to give a bounded function $\bar Z$ of the original variables in the enlarged target region. Gauge averaging is permitted for the gauge-invariant target. The auxiliary seeds are independent of the measured variables. For a fixed bound $M$ on $C$,
$$
 \|P_{W\vee\sigma(V)}(C-Z)\|_2^2\le C' M^2 e^{-c r^{3/2}}.       \tag{2}
$$
In fact against any bounded coefficient of norm at most one in these data the expectation is at most $C'M e^{-c r^{3/2}}$ by (1), since it vanishes in the product kernel. This gives a first norm bound, and the projected function is bounded by $2M$. In particular
$$
 \|Q(C-\bar Z)\|_2+\|P_{\mathscr E}(C-\bar Z)\|_2
                                    \le C'M e^{-c' r^{3/2}}.    \tag{3}
$$
Orthogonal projection differences for any nested subrecords of $W$ have the same bound jointly in sum of squares. This is an average conditional estimate, with no cost for small probabilities of earlier records.

For the passage in (2), take bounded microscopic representatives of the tables in their supporting regions on the common selected sequence. Allow an arbitrarily small enlargement at fixed $i$, well inside the separation. When approximations are required, the scalar measurements are in the corresponding completed raw spaces by the measured construction. Approximate the finitely many inputs in probability and use bounded simple tables on continuity sets. Alternatively for a bounded limit table take a family with the same bound on that compact region by diagonal approximation. Apply (1) to these representatives before passing to the limit. For any fixed list of bounded functions of $V$ retain a common extraction. The coefficient bound holds for every finite table on the exterior data and the retained variables, and passes by bounded approximation to their generated field. In particular one can retain $Z$ itself. No assertion of convergence of a pointwise conditional density at a limiting configuration is required. In (3) conditional expectation over the forward seeds is taken at fixed cutoff. Reflected and translated constructions are transported with the table.

Let $R_*(C)$ denote the odd update after subtracting the far prediction as in the two-window proof. Both operations are contractions, so (3) gives
$$
 \|R_*(C)-R_*(\bar Z)\|_2\le C'M e^{-c'r^{3/2}} .               \tag{4}
$$
Even summing this norm over all $h/b$ blocks and dividing by $h$ costs $o(1)$, since $1/b=\exp(O(i))$. This estimates the contribution of the fine variables to the delayed *conditional* pairing. The field $V$ is common to the target and its reverse draw and must not be resampled independently of the two records.

## Size of the transmitted part

Write $\Delta v=v_b-v_0$. By the endpoint computation of the two-window proof,
$$
 \|QC-\Delta v\|_2\le C_v(\sqrt\ell+\sqrt w+b).
$$
Thus (3) and the row Gram identity give
$$
 \lim_i\frac{\|Q\bar Z\|_2^2}{2b}
 =\lim_i\frac{\|QC\|_2^2}{2b}=\|H^{1/2}v\|^2.                 \tag{5}
$$
The delayed update itself has the full leading energy for any column of positive energy.

There is a useful way to keep the far record in the leading term. The last record predicts $C$ in second norm to $C_v(\sqrt\ell+\sqrt w)$ by comparison with its table for $v_b$. By (2) the projection onto $W\vee\sigma(V)$ predicts $C-Z$ with exponentially small norm. Orthogonal decomposition therefore gives
$$
 \|C-Z\|_2^2
 =\|(1-P_{W\vee\sigma(V)})C\|_2^2+
                       \|P_{W\vee\sigma(V)}(C-Z)\|_2^2
 \le C_v(\ell+w)+ C'M^2 e^{-c r^{3/2}} .
$$
Define $Y=Z-\theta_b Z$ with the reflected forward draws on the disjoint other target region. Then
$$
 \|R_*(C)-(1-P_{\mathscr E})Y\|_2\le C_v(\sqrt\ell+\sqrt w+b)
                                   +C'M e^{-c'r^{3/2}}.          \tag{6}
$$
Indeed both before spatial subtraction approximate $\Delta v$, using the reflected first table at the other end. The right side is $o(\sqrt{bh})$. In particular
$$
 \left|\|R_*(C)\|_2-
     \big(\mathbb E\,\operatorname{Var}(Y\mid\mathscr E)\big)^{1/2}\right|
                                                   =o(\sqrt{bh}).
$$
One can equivalently average over the forward draws in this formula by conditional contraction. The leading random variable uses reached configurations in the two displaced target regions. The far record remains conditioned upon. The lower bound (5) is for the update **before** this conditioning and gives no lower bound on (6).

The packet estimate [conditional decay, (1)](../Archive/03-Conditional-prediction/YM4_Conditional_Decay.md) holds with a spatial side reading already present and a local packet whose size is controlled by its height. The target here is a joint function over the growing spatial box. Moreover $\mathscr E$ leaves out an entire neighbourhood of the sphere. The [conditional boundary gain estimate, (3)–(5)](../Archive/03-Conditional-prediction/YM4_Conditional_Boundary_Gain.md#comparison-with-seeing-the-enclosing-boundary-at-random) permits separated packets with the requisite prior. It cannot be applied successively to touching pieces of $Y$ while keeping all the other pieces in that prior. These estimates therefore do not bound the remaining conditional variance in (6).

## Putting the far observations on the same grid

The spatial subtraction in the scalar pairing permits an enlargement of the far record. This gives a comparison involving only the reached law. Move both endpoint windows inwards by $10\rho$, maintaining reflection. The previous estimates hold with $w+10\rho$ in place of $w$ in the endpoint errors, by the row Gram identity. In particular the errors in (6) are still $o(\sqrt{bh})$. In the starting prediction use the full past at $10\rho+w$. Keep the targets at times $\ell$ and $b-\ell$ as before.

In each shifted endpoint window take the raw region covering the original far measurements, with spatial bases $|x|\le R-3G/2$ and $R+3G/2\le |x|\le L_i$, where $G=h^{2/3}$ and $L_i=\exp(O(i))$ includes the prescribed enclosure and a spare margin. Allow $\rho/20$ extra time on each side for raw representatives. Take $F$ to consist of the reached links on the $\rho/2$ enlargement of each such region at mesh $a_r$. Use the reflected choices at the right end. The two regions and the two targets have disjoint forward dependencies. One may use the common original microscopic input with independent forward uniforms in these four regions, keeping the reflected grid conventions. All the laws in
$$
             d_i^2=\inf_{B}\mathbb E|Y-B(F)|^2                 \tag{7}
$$
are now joint laws of reached links, with the functions defining $Y$ from (6). Take the infimum at finite cutoff over Borel functions clipped to $2M$, and then the ordered limits, extracting together with the other quantities if needed. Equivalently allow bounded families in the completed observation. The conditional mean can be chosen gauge invariant by covariance. This is the original joint probability of the configurations. It does not split into independent distributions of the time regions.

Let $\mathscr E_0$ be the original far measurements in the shifted windows. There are additional physical far measurements $\mathscr E_1$ such that on the common limit
$$
 \|(1-P_{\mathscr E_0\vee\mathscr E_1})D\|_2
    \ \le\ d_i+o(\sqrt{bh}),\qquad
 d_i\ \le\ \|(1-P_{\mathscr E_0})D\|_2+o(\sqrt{bh}),            \tag{8}
$$
where $D=(QC-\theta_b QC)/2$. The mixed formula (7) of the two-window calculation holds with **either** subtraction. In particular the upper comparison applies to a response with exactly the same limiting mixed pairing.

For the second inequality apply (1) at the endpoint regions, separately at each time orientation, with the target neighbourhoods and the other endpoint among the exterior data. Forward randomness used there is independent and can be appended, since its raw arguments are exterior. This simulates the two raw far windows from $F$ with fresh random variables, jointly with $Y$, to $C e^{-cr^{3/2}}$ in variation. Any bounded predictor of $Y$ on $\mathscr E_0$ may be applied to these raw draws using its microscopic representatives. Average the predictor over the fresh draws. By Jensen the squared risk on $F$ is at most the original risk plus $C M^2 e^{-cr^{3/2}}$. Use $\|Y-D\|_2=O_v(\sqrt\ell+\sqrt w+b)=o(\sqrt{bh})$.

For the first inequality use [the enlargement of a measured display, (2)](YM4_Finite_Observation_Times.md#enlarging-the-measured-display) on each endpoint region at $k$ with $a_r/a_k\asymp r^{500}$. Take a simply connected inner base and an outer annulus times the time interval, enlarged by $O(\rho)$ with spare margins. The two components remain at distance greater than $G$ from the sphere. Include a collar of width $C r^2a_r$ for the forward computation from $k$ to $r$ and the display margin $C k^{420}a_k$, both $o(\rho)$. Use the prescribed scalar measurements and include their reflections. These are $\mathscr E_1$. All placements remain within the block. The remote variables needed in the joint comparison are at time distance at least $c\ell$.

Here the separation for the transfer of the display estimate may shrink with $i$. In its one-position proof keep the physical comparison cell fixed, as in (1). Take the inner radius delimiting the extra far raw inputs and forward uniforms to be $c'\ell$ with $c'$ small. It exceeds $k^{420}a_k$ and the reverse reach $C k^{64}a_k$ with room. All exchange cuts lie in that inner neighbourhood. In the larger fixed patch keep the intervening raw annulus in the bounded table. The reflected copies are outside the inner neighbourhood. Thus the same fixed-cell estimate holds for each position. The $\exp(O(k))$ count is absorbed by the error of (2) there. There is no spherical gluing or continuation across the missing spatial band in this use. After recovering the $k$ inputs run the same truncated forward transitions through $r$ inside the collars. Composing the two endpoint replacements costs $C e^{-c r^{5/4}}$ in joint variation with $Y$. For the first replacement one may hold all raw inputs around the second one. For the second, keep the already simulated first region by including its original arguments and private uniforms in the exterior data.

Apply the clipped predictor of (7) to the simulated $F$, average over the simulation, and use Jensen once more. This yields an $\mathscr E_1$ predictor with squared risk at most $d_i^2+C M^2e^{-cr^{5/4}}$ for $Y$. At fixed $i,k$ the conditional average passes to a physical table by the equicontinuity of the measured display probabilities in the finite schedule proof. In particular the finite-cutoff minimisers of (7) need no uniform modulus of continuity. Use bounded representatives and then the limit as in (2). The triangle inequality gives (8). The enlarged far list still has logarithmic enclosure and logarithm of the inverse minimum positive time gap $O(i)$ by the common grid and compatible roundings. The projection of $D$ on that list is odd, has second norm at most $C_v\sqrt b$ and is uniformly bounded. Thus the identical time reversal and crossing argument proves the stated mixed formula.

The comparison removes the microscopic histories from the covariance to be estimated. Its outstanding part is the variance in (7) for the reached law with the spatial band missing. The estimate (5) precludes treating the two time regions as independent purely because their separation in units of $a_r$ diverges.
