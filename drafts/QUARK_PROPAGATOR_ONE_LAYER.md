# The Quark Propagator on One Layer: Complex Fields and the Walk Expansion

Input Q1 of `QCD_EXTENSION_2027_01_02.md`, for a sequence of domains with the single layer T^(k). Core `eef5583b2bbe`;
labels are the Core's. No external result is used. Not reviewed. No manuscript is changed.

**Result.** The inverse of the block-averaged Dirac operator exists at the Core's complex fields, decays exponentially in the
supremum norm, and is a sum over walks of local operators, with constants which do not depend on k, the torus, or the
mass in [0, L] (Theorem 5). The propagator of the quark fluctuation of a step follows (Corollary 7).

**Open after this note.** Several layers and Dirichlet domains; Hölder bounds; the walk form of the determinant.

## 1. Setting

Units: a_k = 1, η := a₀ = L^{−k}, unit blocks B^k(y), y ∈ T^(k). |·| is the ℓ^∞-distance. Spinor fields ψ on T^(0) have
values in ℂ⁴ ⊗ V_R, and ‖ψ‖₂² = η⁴Σ|ψ(x)|².

**The representation.** R is a unitary representation of G. Its matrix entries are polynomials in those of U and U⁻¹, so it
extends to a holomorphic representation of G^c, with R(e^{iX}) = e^{i dR(X)} for X ∈ 𝔤^c. Put
c_R := sup{‖dR(X)‖ : X ∈ 𝔤^c, ‖X‖ ≤ 1}, at most twice the number `eq:representation-constant` of R.

**The operator.** For a configuration 𝐔 let (T_μψ)(x) := R(𝐔(x, x + ηe_μ))ψ(x + ηe_μ). With the projections
P_μ^± := (1 ± γ_μ)/2 let

D(𝐔) := Σ_μ η⁻¹[1 − P_μ^−T_μ − P_μ^+T_μ⁻¹].

At a gauge field this is S + w of the earlier note. It is holomorphic in 𝐔, since T_μ⁻¹ and not T_μ* occurs.

**The average.** Let W(y, x) be the product of transports of `lem:block-average-transports` and

(S_k(𝐔)ψ)(y) := η⁴Σ_{x ∈ B^k(y)} R(W(y, x))ψ(x),   (S̃_k(𝐔)φ)(x) := R(W(y, x))⁻¹φ(y) for x ∈ B^k(y).

Then S_kS̃_k = 1 at every 𝐔, S̃_k = S_k* at gauge fields, and S_k(𝐔)ψ(y) depends on 𝐔 on B^k(y) only. For a ∈ [½, L]
and m ∈ [0, L] the operator of this note is

𝒟(𝐔) := D(𝐔) + m + aS̃_k(𝐔)S_k(𝐔),   G_F := 𝒟(𝐔)⁻¹.

The boundary conditions of the quarks on the torus (periodic or antiperiodic) are signs on the bonds across a seam. In a
cube of side less than the period they are removed by a gauge transformation with values ±1, so they are not mentioned
again.

**The hypothesis (H).** 𝐔 = e^{iηA'}U with a gauge field U, |U(∂p) − 1| ≤ α₀η² for all plaquettes, and a form A' with values
in 𝔤^c, ‖A'‖_∞ ≤ α₁ and ‖∇_UA'‖_∞ ≤ α₁; and

M(α₀ + α₁) ≤ a_F.

Constants depend on L, G, and R only, unless said otherwise, and B, C denote such constants. The condition has the form of
those of `lem:domain-pair` and `lem:cube-field`. It is stronger than `thm:propagators` in that α₁ also carries the factor M.

## 2. The Trivial Field

Here 𝐔 = 1 and the lattice is ηℤ⁴. 𝒟₀ := D(1) + m + aS*S, and S is the mean over the unit blocks.

**Lemma 1.** ‖𝒟₀ψ‖₂ ≥ c_a‖ψ‖₂ with c_a := min{½, a/(2(1 + a²))}, and the same for 𝒟₀*.

*Proof.* Let ‖ψ‖₂ = 1, f := 𝒟₀ψ, x := ‖f‖₂. Since Re⟨ψ, (D + m)ψ⟩ ≥ 0, a‖Sψ‖² ≤ x, so ‖(D + m)ψ‖ ≤ x + √(ax), and
‖Dψ‖ ≤ ‖(D + m)ψ‖. By Lemma 1 of the earlier note with ε = 0, ‖∇ψ‖ ≤ ‖Dψ‖, and by the Neumann gap 4 of a unit block
1 − ‖Sψ‖² ≤ ¼‖∇ψ‖² ≤ ½(x² + ax). Hence 1 ≤ x(1/a + a/2) + x²/2. For x < c_a the right side is less than ½ + ⅛. The adjoint
has −γ_μ in the place of γ_μ, and the proof is the same. *q.e.d.*

**Lemma 2 (the kernel of (D(1) + 1)⁻¹).** Let ((D(1) + 1)⁻¹f)(x) = η⁴Σ_{x'}K(x − x')f(x'). Then
(η⁴Σ_x|K(x)|^{5/4})^{4/5} ≤ C_K with an absolute constant C_K.

*Proof.* On the zone p ∈ [−π/η, π/η]⁴ let s_μ := sin(ηp_μ)/η and w := Σ(1 − cos ηp_μ)/η. The symbol of K is
K̂ = (w + 1 − iΣγ_μs_μ)/Y with Y := Σs_μ² + (w + 1)². Since Σs_μ² + w² ≥ Σ(2 − 2cos ηp_μ)/η² ≥ (4/π²)|p|²,
Y ≥ c(1 + |p|)². For η ≤ 1 and p in the zone η ≤ C/(1 + |p|), so |∂^αs_μ| and |∂^αw| are at most C_α(1 + |p|)^{1−|α|}. By the
quotient rule |∂^αK̂| ≤ C_α(1 + |p|)^{−1−|α|}.
Decompose 1 = Σ_{j=0}^{J}χ_j on the zone into smooth functions, χ_j supported where 2^{j−1} ≤ |p| ≤ 2^{j+1} (|p| ≤ 2 for
j = 0), with the usual bounds of the derivatives, and the last one equal to one near the boundary of the zone, 2^J ~ 1/η;
all of them are smooth periodic functions. For the part K_j of K with the symbol χ_jK̂, integration by parts over the
periodic zone gives |K_j(x)| ≤ C2^{3j}(1 + 2^j|x|)^{−6}. So its norm is at most C2^{3j}2^{−4j·4/5} = C2^{−j/5}, and the sum
over j converges. *q.e.d.*

**Proposition 3.** There are δ₁ > 0 and B₀ with, for λ supported in the block Δ(y'),
sup_{Δ(y)}|𝒟₀⁻¹λ| ≤ B₀e^{−δ₁|y − y'|}‖λ‖_∞.

*Proof.* (a) *Decay in L².* Let ρ be bounded and Lipschitz with the constant δ ≤ 1. Each of the 8 shift terms of
e^ρ𝒟₀e^{−ρ} − 𝒟₀ has norm at most (e^{δη} − 1)/η ≤ 2δ, and the term of the average at most a(e^δ − 1) ≤ 2aδ. For
δ₁ := c_a/(32 + 4a) the sum is at most c_a/2. So e^ρ𝒟₀e^{−ρ} is invertible, its adjoint being bounded below as well, with an
inverse of norm at most 2/c_a. With ρ a truncation of δ₁dist(·, Δ(y')), the L²-norm of u := 𝒟₀⁻¹λ on a block Δ(z) is at
most (2/c_a)e^{−δ₁(|z − y'| − 1)}‖λ‖₂.
(b) *From L² to the supremum.* Let Q_i be the cube |x − y| ≤ ½ + i, a union of blocks. Let φ equal one on Q_i, vanish
outside Q_{i+1} and at the sites next to its boundary, and have the Lipschitz constant 3. Since (D + 1)u = λ + (1 − m)u − aS*Su,

φu = (D + 1)⁻¹F,   F := φ(λ + (1 − m)u − aS*Su) + [D, φ]u,

where |[D, φ]u(x)| ≤ 24 max|u| over the neighbours of x, and |S*Su| ≤ ‖u‖_{L²} of the block. So
‖F‖_{L^r} ≤ C(‖λ‖_∞ + ‖u‖_{L^r(Q_{i+1})}) for r ≥ 2, the term of λ being absent if Δ(y') does not meet Q₃. By Lemma 2 and
Young's inequality ‖u‖_{L^{r'}(Q_i)} ≤ C_K‖F‖_{L^r} with 1/r' = 1/r − 1/5. From r = 2 on Q₃ this gives r = 10/3 on Q₂
and r = 10 on Q₁; on Q₀ = Δ(y) the supremum is at most C_K‖F‖_{L⁵} ≤ C‖F‖_{L^{10}}. With (a) this is the
assertion. *q.e.d.*

## 3. Small Fields

**Lemma 4.** There are ς₀ > 0 and C_E with the following property. Let V = e^{iηa'} on ηℤ⁴ with a form a' with values in 𝔤^c and
‖a'‖_∞ ≤ ς ≤ ς₀. No condition on differences of a' is made.
(i) On a unit block W_V(y, x) = Π_l e^{iV_l} with V_l ∈ 𝔤^c and Σ_l‖V_l‖ ≤ 256C'₃ς.
(ii) 𝒟(V) − 𝒟₀ couples only points in the same or in adjacent blocks, and its norm on ℓ^∞ is at most C_Eς.
(iii) 𝒟(V) is invertible on ℓ^∞(ηℤ⁴), the inverse is holomorphic in a', and for λ supported in Δ(y')
sup_{Δ(y)}|𝒟(V)⁻¹λ| ≤ 2B₀e^{−½δ₁|y − y'|}‖λ‖_∞.

*Proof.* (i) By `prop:relative-average-order`(vi), applied with the trivial background and the order l, the average
V^(l) satisfies ‖V^(l)(c) − 1‖ ≤ C'₃ςL^{l−k}; so V^(l)(c) = e^{iX} with X ∈ 𝔤^c, ‖X‖ ≤ 2C'₃ςL^{l−k}. This is the bound
which does not grow with the number of averages. A path of the family 𝐆(y_{l+1}, y_l) has at most 4L bonds. By
`lem:product`, as long as the sum s of the norms of the exponents is at most 1/128, the logarithm of a product of
exponentials is at most 2s. So the transport along a path has an exponent of at most 16LC'₃ςL^{l−k}, and by the last
statement of `lem:group-mean` their mean is e^{iV_l} with ‖V_l‖ ≤ 128LC'₃ςL^{l−k}. Finally Σ_{l<k}L^{l−k} ≤ 2/L.
(ii) η⁻¹‖R(e^{iηa'}) − 1‖ ≤ 2c_Rς for c_Rς₀ ≤ 1, for each of the 8 shift terms. By (i),
‖R(W_V)^{±1} − 1‖ ≤ 512c_RC'₃ς for 256c_RC'₃ς₀ ≤ 1, and the kernel of S̃S has the total weight one on a block.
(iii) Write E := 𝒟(V) − 𝒟₀. By (ii) and Proposition 3 the series 𝒟₀⁻¹Σ(−E𝒟₀⁻¹)^n converges for ς₀ small: E moves a block by
at most one, which costs a factor e^{δ₁}, and the sums over the intermediate blocks converge with half of the rate. It is
a left and a right inverse, and its terms are holomorphic in a'. *q.e.d.*

So no derivative of the field enters. The reason is that D is of the first order: a change of the gauge field is a bounded
operator, whereas for the covariant Laplacian it contains a difference.

## 4. The Gauge of a Cube and the Local Operators

Let □ ∈ 𝒟_k be a cube of `def:walk-cubes`(i): its side is 2M and its centre c is a corner of a cube of π_k. Its *roots* are the
16 points r = c + (±½, ±½, ±½, ±½) of T^(k). For a root r, an order σ of the four axes, and a fine site x ∈ □ let Γ^{r,σ}(x) be
the path in □ from r to x which runs along the axes in the order σ. Put

v(x) := 𝐔(Γ^{r,σ}(x)),   V_□(b) := v(b_−)𝐔(b)v(b_+)⁻¹ on the bonds b of □,   V_□(b) := 1 on the other bonds of ηℤ⁴,

□ being lifted to ηℤ⁴, and

G_□ := (1/384)Σ_{r,σ}R(v)⁻¹𝒟(V_□)⁻¹R(v), an operator on functions supported in □, with values restricted to □.

**Lemma 5a.** Let (H) hold with a_F small. Then, for all r and σ, ‖R(v(x))^{±1}‖ ≤ 2 and V_□ = e^{iηa'} with ‖a'‖_∞ ≤ C_aM(α₀ + α₁) ≤ ς₀.

*Proof.* A path in □ has a length of at most 8M. On it 𝐔 is a product of elements of G and of factors e^{iηA'}, so Ad and R of its
transport are bounded by e^{CMα₁} ≤ 2. By `cor:moved-plaquette` ‖𝐔(∂p) − 1‖ ≤ ε_Pη², ε_P := √N α₀ + 10α₁, and 𝐔(∂p) = e^{iη²f_p},
f_p ∈ 𝔤^c, ‖f_p‖ ≤ 2ε_P. For b = (x, x + ηe_μ) in □ the two paths Γ(x) and Γ(x + ηe_μ) agree up to the segment in the direction
μ and then run parallel at the distance η along at most three segments of a length of at most 2M. So V_□(b) is a product of at most
6M/η matrices 𝐔(γ)𝐔(∂p)^{±1}𝐔(γ)⁻¹ = e^{±iη²Ad f_p} with paths γ in □ from r. The sum of the norms of the exponents is at most
(6M/η)·2·2ε_Pη² = 24Mε_Pη, and the logarithm of the product at most twice that, by `lem:product`. *q.e.d.*

**Properties of G_□.**
1. *No choice.* G_□ is formed from 𝐔 on the bonds of □ alone: not from U and A' separately, and not from a gauge whose existence is
   assumed. It is holomorphic in A' and does not depend on the torus.
2. *Covariance.* Under 𝐔 → 𝐔^u, v(x) → u(r)v(x)u(x)⁻¹ and V_□ is conjugated by the constant u(r) on □; so
   G_□(𝐔^u) = R(u)G_□(𝐔)R(u)⁻¹. The set of pairs (r, σ) is mapped to itself by every isometry of the lattice which maps the grid
   π_k to itself, reflections included; so G_□ is covariant under these, with the action γ₅γ_μ of the reflections on spinors. This
   is why the average over r and σ is taken. It is an average of operators, so the different gauges need not be close to each other.
3. *Agreement.* If g is supported in □, and x and its neighbours and its block lie in □, then
   (𝒟(𝐔)R(v)⁻¹g)(x) = (R(v)⁻¹𝒟(V_□)g)(x). For the shifts this is the definition of V_□. For the average, the covariance
   W_{𝐔^v}(y, x) = v(y)W_𝐔(y, x)v(x)⁻¹ holds also for the complex v, by `prop:relative-average`(ii) and `lem:group-mean`, because
   ‖Ad_v^{±1}‖ ≤ 2; and v(y) cancels in S̃S.
4. *Bound.* By Lemmata 4 and 5a, for λ supported in Δ(y'), y' ∈ □: sup_{Δ(y)}|G_□λ| ≤ 8B₀e^{−δ_F|y − y'|}‖λ‖_∞ with δ_F := ½δ₁.

## 5. The Walk Expansion

Let h_□ be the partition of `lem:partition-of-unity`: Σh_□² = 1, h_□ vanishes outside the cube of side 4M/3, and its Lipschitz constant is
C_h/M. Put K_F(h) := [h, 𝒟(𝐔)].

**Theorem 5.** There are a_F > 0, M_F, C_F, and B_F with the following properties. Let M ≥ M_F, 20M < ℓ_𝕋, and let (H) hold.
(i) *Identity.* 𝒟(𝐔)Σ_□h_□G_□h_□ = 1 − R_F with R_F := Σ_□K_F(h_□)G_□h_□.
(ii) *Walks.* 𝒟(𝐔) is invertible on the torus, and G_F = Σ_ωG_{F,ω}, the sum over the walks ω = (□₀, …, □_n) with
□_{i−1} ∩ □_i ≠ ∅, where

G_{F,ω} := h_{□₀}G_{□₀}h_{□₀}Π_{i=1}^{n}K_F(h_{□_i})G_{□_i}h_{□_i}.

(iii) *Bounds.* For λ supported in Δ(y') and y, y' ∈ □, sup_{Δ(y)}|K_F(h_□)G_□h_□λ| ≤ C_FM⁻¹e^{−δ_F|y − y'|}‖λ‖_∞. For a walk of
length n, with d(ω, y, y') as in `eq:walk-bound`,

sup_{Δ(y)}|G_{F,ω}λ| ≤ B_F(C_FM⁻¹)^n e^{−½δ_Fd(ω, y, y')}‖λ‖_∞,

and sup_{Δ(y)}|G_Fλ| ≤ 32B_Fe^{−½δ_F|y − y'|}‖λ‖_∞.
(iv) *Locality and covariance.* G_{F,ω} is formed from 𝐔 on the bonds of □₀ ∪ … ∪ □_n alone. It is holomorphic in A', does not depend on
the torus as long as this set is that of a subset of ℤ⁴ of the same shape, and is covariant under gauge transformations and under the
isometries which map the grid π_k to itself, reflections included.

*Proof.* (i) 𝒟h_□G_□h_□ = h_□𝒟G_□h_□ − K_F(h_□)G_□h_□. At a point x of the support of h_□ the neighbours and the block of x lie in □, since M/3 ≥ 2.
By property 3, with g := 𝒟(V_□)⁻¹R(v)h_□λ restricted to □, the value (𝒟(𝐔)R(v)⁻¹g)(x) is that of R(v)⁻¹𝒟(V_□)𝒟(V_□)⁻¹R(v)h_□λ, because
𝒟(V_□) at x reads only points of □. This is (h_□λ)(x), for every r and σ, hence for the average. So the first term is h_□², and the sum
over □ is 1.
(iii) In [h, D] a shift carries the factor η⁻¹(h(x ± ηe_μ) − h(x)), at most C_h/M, and R(𝐔(b))^{±1} is at most 2. In [h, aS̃S] the factor is
h(x) − h(x'), at most C_h/M on a block, and R(W_𝐔(y, x))^{±1} is at most 8, since W_𝐔 = v(y)⁻¹W_{V_□}v(x). So K_F(h_□) is bounded by C/M and
moves a block by at most one. With property 4 this is the first bound. The product over a walk is estimated by inserting the
restrictions to the blocks between the factors and summing over them with half of the rate, as in the proof of `thm:walks`.
(ii) A point lies in at most 16 cubes, so ‖R_F‖ ≤ 16C_FM⁻¹Σ_{z∈ℤ⁴}e^{−δ_F|z|} ≤ ½ on ℓ^∞ for M ≥ M_F. Then 𝒟(𝐔) has a right inverse on a
space of finite dimension, so it is invertible, and G_F = Σ_□h_□G_□h_□ΣR_F^n. The output of K_F(h_□) lies in □, so a term vanishes unless
consecutive cubes meet. A cube meets at most 5⁴ cubes. So at most 16·5^{4n} walks of length n begin at a point, and for
5⁴C_FM⁻¹ ≤ ½ the sum is at most 32 times the bound of the first factor.
(iv) K_F(h_□) reads 𝐔 on bonds of □ when it acts on functions supported in □ at points next to the support of h_□. The rest is §4 and the
covariance of h_□, `lem:partition-of-unity`(iii). *q.e.d.*

**Masses outside [0, L].** For complex z with |z| small, depending on L, G, and R, 𝒟₀ + z has the bounds of Proposition 3 with 2B₀ and
½δ₁, by the same series. So the theorem holds for m in a complex neighbourhood of [0, L], holomorphically in m. Small negative
masses, which the tuning of the bare mass may need, are covered.

**Comparison with the Core.** As for G' in `thm:walks`: the same cubes, partition, walks, and powers of M⁻¹. Simpler: no local sequence with
its Dirichlet domain, no bound of a derivative of G_□, no condition on differences of the gauge field in a cube. Stronger: single
terms are covariant under reflections. This gives the reflections which §3 of the earlier note requires for the bilinear terms, as
far as these terms are formed from walks; the grid π_k is preserved, and a translation by less than M is not covered.

## 6. Consequences

**Corollary 6 (the other side).** Let R̄(g) := R(g⁻¹)^T. The transpose of G_F for the pairing η⁴Σψ(x)·χ(x) is CG_F^{R̄}C⁻¹, with the matrix C with
Cγ_μC⁻¹ = −γ_μ^T. So it has the bounds of Theorem 5, and G_F is bounded with exponential decay between blocks from ℓ¹ to ℓ¹ and from ℓ² to
ℓ² as well.

*Proof.* The transpose of T_μ is the backward shift T_μ⁻¹ of R̄. So D_R^T = Σ[(−γ_μ^T)(T_μ − T_μ⁻¹) + 2 − T_μ − T_μ⁻¹]/(2η), formed with R̄, which is
CD_{R̄}C⁻¹. In the same way (S̃S)^T is S̃S for R̄. And c_{R̄} = c_R. The ℓ²-bound is the interpolation of `lem:block-interpolation`. *q.e.d.*

The maps S_kG_F, G_FS̃_k, and D_Q := a − a²S_kG_FS̃_k, the operator of the block quarks, inherit decay, analyticity, covariance, and walk expansions, since
S_k and S̃_k act within a block.

**Corollary 7 (the propagator of the quark fluctuation of a step).** Let P := S̃₁S₁ with the average S₁ of one step from T^(k) to T^(k+1) at the
field M^k(𝐔), and let b > 0. Then

(D_Q + bP)⁻¹ = N + a²N S_k G_F' S̃_k N,   N := 1/a − (b/(a(a + b)))P,   G_F' := (D + m + a'S̃_{k+1}S_{k+1})⁻¹,   a' := ab/(a + b).

In the units of the step k + 1 the operator in G_F' is that of this note with η/L, the mass Lm, and the coefficient La'. For b = 1 the
map a ↦ La/(a + 1) maps [½, L] into itself. So if Lm ≤ L and (H) holds in the units of the step k + 1, Theorem 5 applies to G_F', and the
propagator of the fluctuation has a walk expansion with the same properties.

*Proof.* The matrix with the rows (D + m + aS̃_kS_k, −aS̃_k) and (−aS_k, a + bP) has D_Q + bP as the Schur complement of its first block. So (D_Q + bP)⁻¹ is the second
diagonal block of its inverse. Computed through the other complement this is N + NaS_k(D + m + aS̃_kS_k − aS̃_kNaS_k)⁻¹aS̃_kN with N = (a + bP)⁻¹. Since
S₁S̃₁ = 1, P² = P, which gives the formula for N, and a²S̃_kNS_k = aS̃_kS_k − a'S̃_kPS_k with S̃_kPS_k = S̃_{k+1}S_{k+1}. Finally L·b·a/(a + b) at b = 1 is
increasing in a, at least L/3 ≥ ½ and at most L²/(1 + L) ≤ L. *q.e.d.*

## 7. What Is Not Proved

1. **Several layers.** Lemma 1 has to be proved for averages over blocks of different sizes, and §4 for cubes at the boundary of two layers. Lemma 2
   and the perturbation argument are not affected. This is needed for the terms with large fields.
2. **Dirichlet domains.** They are not used here, since the local operators live on ηℤ⁴. Whether a later argument needs them for quarks is not
   decided.
3. **Hölder bounds** of G_F, and bounds of ∇G_F in other norms than L². The derivative of 𝒟 with respect to the gauge field is a bounded
   operator (Lemma 4), so the expansion in the gauge fluctuation does not need them at this stage.
4. **The determinant.** log det 𝒟(𝐔) as a sum of local terms, from Theorem 5. It is the first part of input Q2.
5. **The condition M(α₀ + α₁) ≤ a_F** has to be entered among the constants. It is compatible with the lower bound
   C₂₀e^{−½δ₆M} ≤ min{α₀, α₁} of the Core's table for M large. Whether every place which would use G_F satisfies it is not checked.

## 8. Checks

Numerical, no evidence for the estimates: the identities S_kS̃_k = 1, Corollary 7, the transpose of D, and the agreement of §4 (property 3, the
shifts) at random fields with values in SL(2, ℂ) on a lattice of dimension two; the bound of Lemma 1 for η = 1/3 in dimension four at 15
momenta for a = ½, 1, 3.

## 9. Next Step

The determinant: write log det 𝒟(𝐔) − log det 𝒟₀ as a sum over localisation domains from Theorem 5, with the class `def:regular-terms`,
and then Lemma 3 of the earlier note for the sum over the steps.
