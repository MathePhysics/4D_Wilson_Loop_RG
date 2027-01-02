# Quarks and Wilson Lines: What the Construction Gives and What It Does Not

Sources: Paper `1bf5cbc5a99f`, Supplement `f90db4af640e`, Core `eef5583b2bbe` (labels below are theirs). No external
result is used: everything marked **proved** is proved here from linear algebra, Brouwer's theorem, and the three
manuscripts. This note is not reviewed. It changes none of the three manuscripts.

## 0. Answer

1. **Arbitrary representation: no.** The coupling flow (`thm:coupling-flow`) needs a positive first coefficient. With
   W the representation of all fermions written as left-handed Weyl fields, the condition is 11κ > 2κ_W (§1).
2. **W real (this contains QCD with massive quarks): a route, not yet a theorem.** No step of the construction was
   found which fails. Six new inputs are needed (§6); the lemmata of §§2–5 are their starting points.
3. **W not real (chiral in the strict sense): deferred** (the user's decision of 2 January 2027, since it is not
   settled here). What is missing comes before the renormalisation group: a gauge-invariant and local lattice weight for
   the fermions. §7 proves that no gauge-invariant bilinear action supplies it.
4. **Wilson lines:** closed loops keep their normalisation. Open lines ψ̄(x)U(γ)ψ(y) need, besides the perimeter and
   corner factors, two numbers per step at each endpoint (§5).

§§2–6 are written for Dirac fields, each flavour in an irreducible representation and with its own phase symmetry. Real
W which do not come from Dirac fields, such as one Weyl field in the adjoint representation, need the same statements for
the form of Proposition 8(iii); this is not carried out.

### Open Items

| | Missing | Needed for |
|---|---|---|
| Q1–Q6 | the six inputs of §6 | W real |
| W1 | a gauge-invariant, local, bounded fermion weight (deferred) | W not real |
| F679 | open finding in the Core itself (`FINDINGS.md`) | everything, also the pure theory |

## 1. The Representations Which Are Allowed

Let κ_W be defined by Tr(dW(X)dW(Y)) = κ_W tr(XY), as κ in `eq:killing-constant`. A Dirac field in R is W = R ⊕ R̄, so
κ_W = 2κ_R.

**The coefficient.** `eq:one-loop-coefficient` becomes c = (11κ − 2κ_W)/(48π²).

*Derivation (continuum, one loop).* For a Dirac operator, (γ·∇)² = ∇² + E with E = ½γ_μγ_νF_μν, F anti-Hermitian. The
coefficient of t⁰ in the trace of the heat kernel of ∇² + E is (16π²)⁻¹ Tr(F_μνF_μν/12 + E²/2). The spin trace is 4 on
the first term and gives −2F_μνF_μν for E², so the sum is (16π²)⁻¹(1/3 − 1)Tr_R F_μνF_μν = (24π²)⁻¹ Σ|F_μν|²_R. Hence a
change of the cutoff by the factor L changes log det(γ·∇) by −(24π²)⁻¹ ln L · κ_R Σ tr F², F now Hermitian. The
action is (4g²)⁻¹Σ tr F², so the quarks lower the decrease of g⁻² per step by κ_R ln L/(6π²), and
2c = (11κ − 4κ_R)/(24π²). *Status:* the value is computed in the continuum only. The lattice statement, with an error
summable over the steps, is input Q2.

**Consequence.** If c ≤ 0 there is no tube (`def:tube` needs b ≥ b_* = c ln L > 0), and the bare coupling leaves the
region of small couplings after finitely many steps. The method then gives nothing. The largest numbers of Dirac copies of
one irreducible representation with c > 0 are:

| G | representation: copies |
|---|---|
| SU(2) | spin 1/2: 10; spin 1: 2; spin 3/2: 1 |
| SU(3) | **3**: 16; **6**: 3; **8**: 2; **10**: 1 |

No other irreducible representation of these two groups is allowed, even once, as a Dirac field.

## 2. Coercivity of the Block-Averaged Dirac Operator (Proved)

Fine lattice of spacing η = 1/n, n odd, unit blocks, ‖ψ‖² = η⁴Σ|ψ(x)|². T_μ is the covariant shift in R,
∇_μ = (T_μ − 1)/η, and D = S + w is the Wilson operator with parameter one:
S = Σγ_μ(T_μ − T_μ*)/(2η), w = Σ(2 − T_μ − T_μ*)/(2η), γ_μ Hermitian. Q is the covariant average over unit blocks with
the transports along the paths which follow the axes in order, so QQ* = 1. Let ε := η⁻² max_p ‖R(U(∂p)) − 1‖.

**Lemma 1.** D*D ≥ Σ_μ∇_μ*∇_μ − 42ε.

*Proof.* S* = −S and w* = w ≥ 0, so D*D = −S² + w² + [w, S]. Put A_μ := ∇_μ*∇_μ = (2 − T_μ − T_μ*)/η². Each commutator
of two shifts (or adjoints) in different directions has norm at most εη².
(a) −S² = −Σ(∇ˢ_μ)² − Σ_{μ<ν}γ_μγ_ν[∇ˢ_μ, ∇ˢ_ν] with ∇ˢ_μ = (T_μ − T_μ*)/(2η); each of the 6 commutators has norm at most
ε.
(b) [w, S] is a sum over the 12 ordered pairs μ ≠ ν of −γ_ν[T_μ + T_μ*, T_ν − T_ν*]/(4η²), each of norm at most ε.
(c) w² = (η²/4)(ΣA_μ² + Σ_{μ≠ν}A_μA_ν). With B_μ := ∇_μ, ‖B_μ‖ ≤ 2/η,
A_μA_ν = B_μ*B_ν*B_μB_ν + B_μ*[B_μ, B_ν*]B_ν, and B_μ*B_ν* = (B_μB_ν)* + [B_ν, B_μ]*; so A_μA_ν is |B_μB_ν|² up to
8ε/η², and the 12 pairs contribute at least −24ε.
(d) For one direction, −(∇ˢ_μ)² + (η²/4)A_μ² = (2 − T_μ² − T_μ*² + 6 + T_μ² + T_μ*² − 4T_μ − 4T_μ*)/(4η²) = A_μ.
The errors add up to 6 + 12 + 24 = 42. *q.e.d.*

**Proposition 2.** If ε ≤ 1/50 and 0 ≤ m ≤ 1, then ‖(D + m + Q*Q)ψ‖ ≥ ¼‖ψ‖, uniformly in η and in the volume.

*Proof.* Let ‖ψ‖ = 1, f := (D + m + Q*Q)ψ, x := ‖f‖. Since Re⟨ψ, (D + m)ψ⟩ ≥ 0, ‖Qψ‖² ≤ Re⟨ψ, f⟩ ≤ x. Hence
‖(D + m)ψ‖ ≤ x + √x, and ‖Dψ‖ ≤ ‖(D + m)ψ‖, the cross term 2m Re⟨ψ, Dψ⟩ being nonnegative. By Lemma 1,
‖∇ψ‖² ≤ (x + √x)² + 42ε.
In a block let φ(x) := R(U(Γ_{y,x}))ψ(x), so that Qψ(y) is the mean of φ. The loop formed by a bond of the block and its
two paths spans at most 3n/2 plaquettes, so |∂φ| ≤ |∇ψ| + 2ε|ψ| on the bond. The first nonzero eigenvalue of the
Neumann Laplacian of the block is (4/η²)sin²(πη/2) ≥ 4. Therefore
1 − ‖Qψ‖² ≤ ¼Σ‖∂_μφ‖² ≤ ½‖∇ψ‖² + 8ε². Together, with (x + √x)² ≤ 2x² + 2x,
1 ≤ 2x + x² + 21ε + 8ε² ≤ 2x + x² + 0.4232, so x ≥ 1/4. *q.e.d.*

The operator has finite range on the scale one, so conjugation with exponential weights of small rate changes it by a
small operator, and its inverse decays exponentially with constants which depend on nothing but R and G. The bound holds
without a mass and without a sign of D. It is the analogue for quarks of the lower bound on which the walk expansions of
Core, `sec:propagators`, rest.

**Lemma 3 (the determinants telescope).** Let D_Q := 1 − Q(D + Q*Q)⁻¹Q*. Then det D = det(D + Q*Q)·det D_Q, and if D is
invertible, D_Q⁻¹ = 1 + QD⁻¹Q*.

*Proof.* The matrix with the rows (D + Q*Q, −Q*) and (−Q, 1) has the Schur complements D and D_Q. The block of its inverse on
the coarse space is D_Q⁻¹, and inverting through the other complement gives 1 + QD⁻¹Q*. *q.e.d.*

So the sum over the steps of the fermionic Gaussian factors is log det D₀ − log det D_k up to constants: the same form
F_k − F₀ as in Supplement, `prop:exact-decomposition`, and without a gauge-fixing term. Moreover, for m > 0,
‖(D + m)⁻¹‖ ≤ 1/m at **every** gauge field, because w ≥ 0; so the operator of every level satisfies
‖D_Q⁻¹‖ ≤ 1 + 1/m.

## 3. The Counterterms (Proved)

The reflection of the axis μ acts on spinors by γ₅γ_μ.

**Lemma 4.** (i) A matrix which commutes with γ₅γ_μ for all four μ is a scalar. (ii) A matrix which commutes with γ₅γ_ν for
ν ≠ μ and anticommutes with γ₅γ_μ is a multiple of γ_μ. (iii) A matrix which commutes with γ₅γ_ν for the three ν ≠ v is in
span{1, γ_v}.

*Proof.* The matrices e_μ := γ₅γ_μ satisfy e_μe_ν + e_νe_μ = −2δ_μν, so four of them generate all 4 × 4 matrices; this is
(i). Three of them generate an algebra of dimension 8, because their product is a multiple of γ_v and not a scalar; it is
the sum of two full 2 × 2 matrix algebras, each acting once on ℂ⁴, and its commutant has dimension 2. It contains 1 and γ_v,
which is (iii). In (ii) the matrix is a + bγ_μ by (iii); γ_μ anticommutes with e_μ and 1 commutes, so a = 0. *q.e.d.*

**Consequence.** In the effective action the gauge-invariant terms bilinear in the quarks which do not contract are
m ψ̄ψ, by (i), and z ψ̄γ·∇ψ, by (ii) and the permutations. There is no term with γ₅ and no term which distinguishes the
axes. Terms with four quark fields have dimension six and contract. So two numbers per step are new: the mass and the
normalisation of the field.

**A difference from the pure theory.** Lemma 4 uses reflections. Core, `def:regular-terms`, has them only for the sum over
all domains at minimal configurations near the trivial data, clause (iv); the clauses (v) and (vi) for single terms have
translations and permutations only, and with these alone the term ψ̄(Σγ_μ)(Σ∇_ν)ψ is not excluded. Clause (iv) has to be
stated and proved for the bilinear terms as well.

**Lemma 5 (coupling and mass together).** Let c > 0, let the tube be that of `thm:coupling-flow`, and let H be the set of
its histories with x_K = t. Suppose that the decrements β_{j+1} and the mass shifts δ_{j+1} are continuous functions of the
histories (x_i, m_i)_{i≤j} with |m_i| ≤ ρ, that the decrements satisfy `eq:beta-window`, and that
|δ_{j+1}| ≤ ρ(1 − 1/L). Then for every |m̄| ≤ ρ there are bare values (g₀, m₀) whose flow x_{j+1} = x_j − β_{j+1},
m_{j+1} = L(m_j + δ_{j+1}) ends at g_K = ḡ, m_K = m̄ and stays in the set.

*Proof.* On the compact convex set H × [−ρ, ρ]^{K+1} define x'_i := t + Σ_{j≥i}β_{j+1}, m'_K := m̄, and
m'_j := L⁻¹m_{j+1} − δ_{j+1}. By `eq:beta-window`, x' satisfies `eq:tube-window` and ℓ_i ≤ x'_i ≤ u_i, so x' ∈ H; and
|m'_j| ≤ ρ/L + ρ(1 − 1/L) = ρ. The map is continuous, and by Brouwer's theorem it has a fixed point, which is a flow with the
two end values. *q.e.d.*

This replaces the intermediate value theorem of `sec:flow-proof`. The bare mass is tuned, as it must be: a mass grows by the
factor L per step, and the Wilson term protects nothing.

## 4. The Steps, the Large Fields, and the Positivity

**The identity of the step carries over (proved).** Core, `thm:step-identity`, is linear in the function Φ and needs of it
only boundedness and invariance under the gauge transformations u of the blocks which equal 1 at the points of the coarse
lattice. Let F(V, ψ, ψ̄) be gauge invariant with values in a Grassmann algebra, and integrate the quarks of the step first,
against exp(−(Ψ̄ − ψ̄Q*)(Ψ − Qψ)). The result Φ(V; Ψ, Ψ̄) satisfies Φ(V^u; Ψ, Ψ̄) = Φ(V; Ψ, Ψ̄) for these u, because Q is
covariant and ends at points where u = 1, and the substitution ψ → R(u)ψ, ψ̄ → ψ̄R(u)⁻¹ has the Berezinian one. So each
coefficient of Φ in Ψ, Ψ̄ satisfies the hypothesis, and the theorem applies coefficient by coefficient. This needs the quark
average on every block on which the gauge is fixed.

**Large fields cost a volume factor only (proved for one set).** Let ‖F‖ be the sum of the moduli of the coefficients of an
element of the Grassmann algebra. Then ‖FG‖ ≤ ‖F‖‖G‖, |∫F| ≤ ‖F‖, and ‖exp(ψ̄Mψ)‖ ≤ exp(Σ|M_ij|). If the rows of M are
summable with a bound C, a region with N points costs at most e^{C'N}, at every gauge field and without inverting
anything. Quarks therefore need no large-field decomposition of their own. Costs of this form are those which the Core pays
from the small factors: the reserve of `prop:large-field-factors` has the exponent p_⋆ > 4r + 1 for this reason, and
`prop:large-field-weight` allows any factor exp(B_h P(X)) after γ_q is decreased.

**The R-operation.** Its denominator 𝒩_X (`prop:box-denominator`) contains the gauge field alone, and its maps are defined
for complex measures (`def:box-weight`(iv)). With quarks the box needs in addition a normalised Berezin integral. Any
normalised one will do, since the discrepancy is a factor of the form e^{CN} against the small factor of the component. This
is a plan, not a proof: the new **R**-terms have to be put into the class.

**Where positivity is used.** It enters `thm:stopping-identity` (the convex combination) and `thm:inductive`(i).

**Lemma 6 (the bound without positivity).** Let τ_ℓ be complex measures, f_ℓ functions, and 0 < θ ≤ 1 with
|τ_{ℓ₀}(1)| ≥ θ‖τ_{ℓ₀}‖ > 0, |f_{ℓ₀}| ≤ B, and Σ_{ℓ≠ℓ₀}‖τ_ℓ‖(1 + sup|f_ℓ|) ≤ δ‖τ_{ℓ₀}‖ with δ ≤ θ/2. Then
|Σ_ℓτ_ℓ(f_ℓ)| ≤ (2/θ)(B + δ)|Σ_ℓτ_ℓ(1)|, and the right side is not zero.

*Proof.* The numerator is at most (B + δ)‖τ_{ℓ₀}‖, and the denominator at least (θ − δ)‖τ_{ℓ₀}‖ ≥ (θ/2)‖τ_{ℓ₀}‖. *q.e.d.*

The price is that δ must be small. The paper's δ_LF tends to zero with ḡ at a fixed level, but it contains the number N_q⁴ of
points of the last lattice. So ḡ has to be small depending on T/u and q, whereas γ₀ of `thm:main` does not depend on the
torus.

**Massive quarks.** For a mass m̄ > 0 at the last scale, ‖D_Q⁻¹‖ ≤ 1 + 1/m̄ at every gauge field (§2), so the last quark
integral would be det D_Q(1 + small) for ḡ small depending on m̄ and N_q, once Q1–Q4 of §6 give the bounds of the
other terms. Since det(D + m) is real (γ₅Dγ₅ = D*) and does not
vanish for m > 0, and is positive for m large, it is positive; the same holds for det(D + m + Q*Q), and so for det D_Q.
Then θ is close to one on ℓ₀, for any number of flavours with positive masses. The masses in this argument are those of the operator in the exponent after renormalisation,
not the bare ones, which may be negative.

## 5. Wilson Lines

**Closed loops.** An insertion on a loop which contains quark fields has at least dimension three, while the line carries
dimension one; by this count it contracts at least like L⁻². So no new coefficient is expected, and `eq:normalisation-product` keeps its form:
a perimeter term and a term for each corner, with other values (to be proved with Q5). Two statements of the paper change.
- `rem:winding`: the map τ changes the quark action unless z acts trivially in R. With quarks in the defining representation
  of SU(N), loops which wind are no longer forced to vanish.
- Loops of every irreducible representation π remain allowed, independently of R.

**Open lines.** Let γ run from y to x.
- Without quarks at its ends its expectation vanishes: the gauge transformation at y alone multiplies π(U(γ)) by π(h), and
  ∫π(h)dh = 0 for π irreducible and nontrivial.
- With quarks, a gauge-invariant coupling of the line in π to a quark in R is an element of Hom_G(π, R). So π must occur in
  R; for R irreducible, π = R and the coupling is unique up to a factor.

**Proposition 7 (the endpoint).** Let v be the direction of the line at its endpoint y. The part of the effective endpoint
which does not contract is (ζ₊P₊ + ζ₋P₋)ψ(y) with P_± := (1 ± γ_v)/2 and two numbers ζ_±, which depend on the step and on
R, and not on the line, its length, or v.

*Proof.* A gauge-invariant local endpoint with one quark and no derivative is Γψ(y) with a 4 × 4 matrix Γ. It is invariant
under the reflections of the three axes orthogonal to v, which fix the ray; so Γ ∈ span{1, γ_v} = span{P₊, P₋} by
Lemma 4(iii). A derivative or a further field raises the dimension by at least one. The isometries of the lattice carry one
direction to every other. *q.e.d.* (The covariance under reflections is an input here, as in §3.)

**Normalisation.** For spin components s, s' ∈ {+, −} the observable is ψ̄(x)P_{s'} U(γ) P_sψ(y), with the projections of
the directions at the two ends. Its normalisation is the perimeter and corner product of γ times the two endpoint products
∏_k ζ_{s,k} and ∏_k ζ̄_{s',k}. Each factor ζ_{s,k} contains L^{−3/2} and the normalisation of the quark field. A family of
lines and loops is normalised by the product over its members, and it must contain each flavour as often as ψ̄ as it does as
ψ, or its expectation vanishes.

**Contractions.** The two ends of a line, or the ends of two lines, may be joined by the quark propagator of a step. By §2 it
is at most of the order e^{−c d_j} at the distance d_j = d L^{K−j} in units of the step. Against the normalisation, which
loses a fixed power of L per step, the sum over the steps converges like the cross terms of `lem:cross-total`. The endpoints
must be separated from each other and from the corners, a condition of the kind of r(C).

*Status of this section:* the algebra is proved; that the dressed lines are reproduced by a step is input Q5.

## 6. W Real: The Six Inputs Which Are Missing

Target: G simple, W real with 11κ > 2κ_W, quark masses m̄ > 0, torus and level fixed, ḡ small depending on them. Claim to be
proved: the renormalised expectations of families of admissible loops and open lines are bounded uniformly in K and
converge.

| | Input | Model in the manuscripts | What is done here |
|---|---|---|---|
| Q1 | quark propagators in the Core's complex spaces, their walk expansions, derivatives in the background, several layers | Core, `sec:propagators` | the coercivity (Prop. 2) at real fields, one layer |
| Q2 | the fermionic coefficient on the lattice, error summable over the steps | Supplement, `prop:one-loop-window` | the decomposition (Lemma 3), the value in the continuum |
| Q3 | the class of densities with values in a Grassmann algebra; step and operation on it | Core, `thm:step-density`, `thm:r-operation` | the identity of the step; the volume cost |
| Q4 | continuity and bounds of mass and field normalisation; reflections for bilinear terms | Core, `prop:coupling-continuity`, `def:regular-terms`(iv) | the counterterms (Lemma 4), the tuning (Lemma 5) |
| Q5 | dressed lines with endpoints; insertions containing quarks | Paper, `sec:inductive-class`, `sec:flat-part` | the form of the endpoint (Prop. 7) |
| Q6 | the comparison of two cutoffs, with the tuned masses of both runs | Supplement, sections on two runs; Paper, `sec:cauchy` | nothing |

Q1 comes first, since Q2–Q6 use it. Q3 and Q6 are the largest. The uniform bound needs Q1–Q5 and the limit Q6 as well.
Reflection positivity is a separate matter: the paper's proof splits the plaquette action, and the quark action across the
plane has to be split as well, which is not done here. The non-Gaussianity theorem was not examined with quarks.

## 7. W Not Real

**Proposition 8.** Consider a bilinear action ½χᵀKχ of left-handed Weyl fields χ in W, gauge invariant, invariant under
translations at U = 1, and of finite range, with the symbol K(p).
(i) If W is not equivalent to its conjugate, then K(p_*) is singular at each of the 16 momenta p_* ∈ {0, π/η}⁴.
(ii) If the action is also invariant under the rotations of the lattice and W carries no nondegenerate invariant symmetric
bilinear form, then K is singular at p_* = (π/η, …, π/η).
(iii) If W carries such a form s, the Wilson term with the matrix ε ⊗ s is gauge invariant and gives all momenta p_* ≠ 0 a
mass of the order 1/η.

*Proof.* K(p)ᵀ = −K(−p), and −p_* ≡ p_*, so K(p_*) is an antisymmetric form on S ⊗ W, with dim S = 2, invariant under
constant gauge transformations. If it is nondegenerate, it identifies S ⊗ W = W ⊕ W with its dual W̄ ⊕ W̄, and comparing the
multiplicities of the irreducible constituents gives W ≅ W̄; this is (i). In (ii), p_* is fixed by all rotations. The forms
on S invariant under them are the multiples of the antisymmetric ε, because the symmetric forms are the three-dimensional
representation on self-dual 2-forms, which has no invariant vector. So K(p_*) = ε ⊗ s, and s is symmetric because K(p_*) is
antisymmetric. (iii) ε ⊗ s is antisymmetric, as a mass matrix of anticommuting fields must be, and the symbol of the Wilson
term is Σ(1 − cos ηp_μ)/η. *q.e.d.*

So "real" is the exact boundary of Wilson's method. It contains every Dirac field (W = R ⊕ R̄ with the pairing) and single
Weyl fields in real representations, for example the adjoint. A single Weyl field of SU(2) with spin 3/2 is self-conjugate
but not real, and lies outside, as do the representations usually called chiral.

**What is missing (W1).** One needs a function 𝒟_W(U) of the lattice gauge fields, in the place of a determinant, which is
gauge invariant; local, so that at regular fields its logarithm is that of a determinant with the properties of §2 plus
terms of the class `def:regular-terms`, uniformly in K; bounded by e^{CN} at all fields; and covariant under the lattice
rotations and translations. By Proposition 8 it is not the integral of a gauge-invariant bilinear action. We do not
construct it. Its values are complex, so that Lemma 6 would need in addition a lower bound θ > 0 for the small-field
term, and Q1–Q6 would be needed as well.

## 8. Next Step

Q1 at one layer and complex fields: extend Proposition 2 to the pairs of Core, `def:regular-pairs`, by perturbation from
real fields, and derive the walk expansion of (D + m + Q*Q)⁻¹ as in Core, `sec:propagators`. Every later input uses it.
