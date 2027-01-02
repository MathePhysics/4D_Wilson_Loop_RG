# Carrying a bounded observation through Core's operation

Use the real positive measures of [Core, The Densities of All Orders](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23617) with the coupling recursion, on a finite periodic lattice. In this note a seed has exactly the meaning of [Core, The Data of the Exponentiation of an Operation](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23544). It includes the mark of a first-class component summed into the new density and the variables integrated with it. Distances are face-adjacency distances on $\pi_n$, of mesh $M a_n$. We take total variation to be the supremum over functions of modulus at most one.

### A positive transition for observations

Write $V$ for the scale-$n$ field just before the operation. For each orientation choice the [decomposition lemma](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L16329) gives equality of the **image measures on $V$** before and after the sum over treatment sets. We may therefore first disintegrate this latter positive sum over $V$, keeping the incoming $V$ and drawing the label, treatments and old component variables from this conditional probability. Include the uniform orientation average in the joint measure before disintegrating. This gives the correct orientation weights even when the possible treatments depend on the label. The factors $\Pi^\Theta_X$ themselves are not probabilities at a fixed ungauged configuration.

For a treated box write $v_{\rm out}$ for the exterior in [the box kernel](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L16089). Draw the new field and the class together from
$$
 Q_X(dv',1\mid v_{\rm out})=\chi(v')\bar\nu_X(dv'\mid v_{\rm out}),
 \qquad
 Q_X(dv',2\mid v_{\rm out})=(1-\chi(v'))\nu_X(dv'\mid v_{\rm out}).
$$
Here $\chi$ includes its dependence on the fixed exterior. Its gauge invariance gives $\bar\nu_X(\chi)=\nu_X(\chi)$, so the total mass is exactly one. Take the product on the disjoint treated boxes. This is [the operation on a term](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L16414). In particular given treatment, orientations and exterior, the new draws, including the class choices, are independent of the incoming observation. This statement precedes the regrouping of terms.

To carry the microscopic probability space, append this kernel after the ordinary average at each step, sampling the incoming decomposition given the field as above. By induction its unobserved field marginal is the Core measure at every order. This specifies one coupling where the Core identities specify only marginals. In particular it need not coincide with a distinguished joint law of dressed loops or with the noisy straight kernels of IV. No assertion here identifies the marked estimates of these constructions with the conditional law of a microscopic observation.

For a bounded microscopic mark $D$ the new numerator on any output observation $B$ is exactly the integral of $D$ times the conditional probability of $B$ under this kernel. Its derivative relative to the new unmarked measure is the conditional expectation of $D$. This works for the four marks $D,DF_+,DF_-,DF_+F_-$ simultaneously, without moving a hard cutoff through a derivative. For a spatially specified gauge observation one can average its frame together with all readings, or retain the frames and work by disintegration. For a general observation $S$ use $D=1_{\{S\in B\}}$ for Borel events and the regular conditional law for the full observation. No density of $S$ in Haar coordinates is needed.

### An estimate for the summed first-class components

Fix the output term and retained variables in [the exponentiation of the operation](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23584), including the variables pending in the second class. Call this information $C$. Use the real integrand. Let $Y_A$ record **all** the occupied seeds whose bodies intersect the set $A$ of grid cubes, with their internal integration variables. Absence is part of the record. Let $B$ be another set of cubes, and $d=d(A,B)$. Uniformly in the retained data on the occupied support,
$$
 \left\|\mathcal L(Y_A,Y_B\mid C)
      -\mathcal L(Y_A\mid C)\otimes\mathcal L(Y_B\mid C)\right\|_{\rm TV}
        \le C_0\,\eta_n\,\min(|A|,|B|)\,e^{-c d},\qquad
              \eta_n=\tau e^{3N}.                                 \tag{1}
$$
Here $N,\tau$ are the bounds of Core's operation at order $n$ and $\eta_n$ is smaller than every power of $\hat g_n$ in the regime of that lemma. Empty records and steps without an operation give zero. The bound also holds for arbitrary observations of the respective records. In particular it is independent of the number of outcomes of either observation.

**Proof.** The conditional weight of the erased family $F$ and its fields $\omega$ is
$$
     \Xi^{-1}w_F(\omega)
         \exp\!\left(\sum_Y f_F(Y,\omega)\right)\mu_F(d\omega).
$$
This is the disintegration of the positive unexpanded summands before the logarithm in Core. [The component formula](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23442) permits bounded Borel factors of the erased fields. Equivalently use the unexpanded equality of measures at fixed retained variables and insert the factor before doing the integrals. On the real support each contribution is nonnegative relative to the empty-family reference, by the positive box kernels and the positive original terms. We can consequently use $|w_F|$ and $\operatorname{Re}f_F$ in this formula, taking the modulus of the whole summand. This is not a claim of positivity of the connected expansion coefficients.

Extend $f_F(Y)$ by zero to all other connected cube sets. Set $a_Y=\alpha e^{-\kappa'd_n(Y)}$, and introduce optional occupied sets $Y$ by the identity
$$
  \exp(\operatorname{Re}f_F(Y))
      =e^{-a_Y}(1+b_F(Y)),\qquad
  b_F(Y)=e^{a_Y+\operatorname{Re}f_F(Y)}-1
                 \in[0,\,2e^2 a_Y].
$$
Use the same factor $e^{-a_Y}$ for every family, including the empty family. This finite product constant cancels on normalising. The joint measure is now positive. Its objects are occupied seed bodies and the optional occupied sets, each type with its own labels. Join two objects when their cube sets meet or share a face. The weight factors over connected components by [Core's admissibility, product and locality clauses](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L22409). In particular a selected optional set in one component reads no separated seed component. A component consisting only of optional sets is allowed.

For an object $o$ let $s_o$ be its cube count and $w_o$ its majorant $\tau_\sigma$ or $2e^2 a_Y$. The mass of an isolated specified connected family $J$ before its normalisation is bounded by $\prod_{o\in J}w_o$ after integrating its internal variables. Define
$$
          b_*=\sup_z\sum_{o\ni z} w_o e^{3s_o}.
$$
It is at most $\tau e^{3N}+C\alpha$. Indeed $s_Y\le 2^9(1+d_n(Y))$ and [the domain sum](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L610) applies with $\kappa'-3\cdot 2^9$. The rates in Core have this reserve. Both terms tend to zero by [the actual operation parameters](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L23568), since $N=O(\ell_n^{4r})$ and $p_\star>4r+1$. Work with the upper coupling small enough that $18b_*\le1$.

Take two independent copies of the augmented conditional measure and join objects also between copies by the same rule. For every specified connected family of coloured objects $J$, the probability it is a whole component is at most $\prod_{o\in J}w_o$. Removing it leaves a pair of admissible configurations, and the remaining sum with the avoidance constraint is at most the unconstrained positive partition sum squared. This cancels the denominator. No estimate in inverse powers of the empty-family probability is used.

Here is a rooted sum bound. Give each coloured object weight $u_o=w_o e^{s_o}$. The total weight of all connected families containing a fixed root $o$ is at most $u_o e^{s_o}$. To see this restrict family size first, remove the root and bound each remaining component by summing over one neighbour of the root which it contains. The unordered families of components are bounded by the exponential series. The induction closes because
$$
         \sum_{o'\text{ adjacent to }o} u_{o'}e^{s_{o'}}
                  \le 18 s_o b_*\le s_o
$$
by the nine choices of cube per site and the two colours. This is the rooted argument of [Core's connected-piece estimate](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L22383).

If a joint component has a seed meeting $A$ and a seed meeting $B$, then $\sum_{o\in J}s_o\ge d+1$. Reserve the exponential of this total in the preceding bound and sum over root seeds meeting $A$. The result is at most $2 |A|\tau e^{2N} e^{-d}$. One can root at the smaller endpoint. Finally interchange the two colours on every joint component containing a seed meeting $A$, moving the internal variables with the objects. This is a measure-preserving involution by factorisation over components. It exchanges the entire $A$ records. It leaves the $B$ records alone unless a joint component joins the two sets. This couples the joint and product laws with the asserted error, proving (1).

### A multiscale replacement, including subsequent conditioning

Use a fixed physical period and two regions of interest at physical distance at least $d_0>0$. One can take the upper packet and the union of the lower packet and side observations, at a fixed positive clearance and for sufficiently small observation widths. At each order let $A_n,B_n$ be the sets of $\pi_n$ cubes meeting these regions. Only the seed records are being separated. Write $h_n$ for the physical mesh at that order and $s_n=M h_n$. Use orders with $s_n\le s\ll d_0$. There is a probability on the same history space with the following properties.

* At each of these operations the two seed records are independent conditional on the retained term and variables $C_n$. Their conditional marginal kernels are the ones from the original operation, with versions extended on null sets.
* The total variation change of the **whole history**, including the microscopic input, is bounded by
$$
    C_P\sum_{n:s_n\le s}\eta_n\,s_n^{-4}\exp(-c d_0/s_n)
                         \le C_{P,d_0}\exp(-c' d_0/s).              \tag{2}
$$

To prove this, keep the joint probability constructed above, including the variables of the positive regrouping. At one operation the output field is a function of $C_n$ and all later forward steps need only this output field. The operation can therefore be read in reverse in the following order. Given the output, sample $C_n$, then the two seed records at $C_n$, then the remaining erased variables and the incoming field conditional on these records and $C_n$. The earlier forward history has its original reverse conditional law at the incoming field. This is disintegration of one finite probability. All spaces at a fixed cutoff are standard Borel. In particular one need not choose an analytic version of a conditional kernel at a hard observation.

Replace the joint draw of the two records by the product of their marginals, keeping the last conditional kernel on its original support. For a pair outside that support use a fixed completion, keeping the two sampled records as auxiliary coordinates. Such completions can give inconsistent histories. Their probability is charged to the total variation bound and no Core identity is used on them. Extend the reverse kernels on exceptional conditioning values by independent records. Thus at later reverse draws the conditional law still uses the prescribed product, even if a previous draw in reverse has changed the distribution of its arguments. For orders read in sequence in reverse, telescope kernel differences with the original law up to each replacement and probability kernels afterwards. Each term costs at most (1) since applying a common kernel contracts variation. The number of cubes is at most $C_P s_n^{-4}$ and the grid distance is at least $d_0/s_n-O(1)$ in the physical torus metric. The geometric progression of $s_n$ proves (2) uniformly in the starting cutoff. There is no assertion at the last physical scales where the two regions can meet a single cube.

For any observation $S$, including a singular microscopic quotient measurement, and any bounded mark $|f|\le M_0$, the difference of the two optimal integrated squared prediction risks is at most $4 M_0^2$ times (2). Indeed take the infimum over the same predictors, clipped to the ball of radius $M_0$. Similarly the integral of the conditional covariance of two bounded marks of size at most $M_0$ changes by at most $C M_0^2$ times (2), by polarisation and the bound for the raw product. This is a comparison of averaged quantities. A small probability set of side outcomes need not have a uniform conditional estimate. Apply it to fixed bounded restarts before taking any physical column approximation. All inequalities hold at finite cutoff, so one may take the cutoff upper limit first for fixed $s$ and outer data, then let $s$ decrease. The constants need not be uniform in the period or the selector removal. A bounded positive microscopic selection with fixed upper and lower bounds changes (2) by at most a fixed factor after reweighting both probabilities. Conditional independence in the first bullet concerns the comparison law **before** this reweighting.

### What the bound removes from a connected term

At one operation let $D$ be an observation of the $B$ record and $C$ only. Let $F_+$ read $Y_A,C$ and $F_-$ read $Y_B,C$, with bounds $M_0$. In the product experiment
$$
             \operatorname{Cov}(F_+,F_-\mid C,D)=0 .
$$
For the true kernel the expected absolute value of this covariance at fixed $C$ is bounded by $C_1 M_0^2$ times the right hand side of (1). For example subtract the $A$ mean given $C$ from $F_+$ and the true mean given $C,D$ from $F_-$. Multiply their product by a bounded phase depending on $C,D$ to obtain the absolute integral. This integrand has product expectation zero and norm at most $4M_0^2$. The bound holds for all outcome spaces of $D$.

For a general microscopic side mark, (2) still controls the error in the full averaged quantity. It does not assert that this mark only reads the $B$ record and $C$. In [the ordinary step identity](../../../../Continuum%20Limit%20Manuscripts/BALABAN_CORE.tex#L13190) it can read the inner fluctuation through the reconstruction of the old field. Moreover the two draws in (2) have marginal kernels depending on the same retained fields. Conditional independence of the draws leaves the covariance of the conditional means over the retained fields. This effect is present even if the family of first-class components is empty. The estimate removes the direct statistical dependence between the separated discarded records, without claiming suppression of that remaining covariance.
