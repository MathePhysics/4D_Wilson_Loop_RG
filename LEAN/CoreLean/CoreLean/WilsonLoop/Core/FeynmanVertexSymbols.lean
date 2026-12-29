module

public import CoreLean.WilsonLoop.Core.VertexNumerator
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Lp.PiLp
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Trigonometric.ChordDefect

/-!
# The vertex symbols of the Feynman gauge and the numerators of its bubbles

Supplement `S-eq:vertex-symbols`, `S-lem:naive-continuum`, `S-eq:bubble`: the symbols `v¹` of the
vertices of first order in the background `b` of the Feynman gauge functional
`B_F = -½ log det(𝐇 + D_U D_Uᵀ) + log det(D_Uᵀ D_U)` (`S-eq:feynman-functional`) on the bare
lattice, in the midpoint phases of the source, and the numerators
`tr_f[v¹(ℓ + ξ, -ξ)[b̂(-ξ)] v¹(ℓ, ξ)[b̂(ξ)]]` of its two bubbles (`S-eq:bubble`,
`vertexNumerator`), which satisfy the hypotheses of the infrared lemma `S-lem:infrared` with the
quadratic parts of `S-lem:angular-coefficient`, step "Traces".

## The vertices

The parts of first order in `b` of the operators of `B_F` are local and gauge covariant, so that
each is `Σ_κ ad b_κ ⊗ (a stencil)`: the vertex symbol at the loop momentum `ℓ` and the external
momentum `ξ` is `v¹(ℓ, ξ)[β] = Σ_κ ad β_κ ⊗ W_κ(ℓ, ξ)`, `W_κ(ℓ, ξ)` a matrix on `ℂ^d` for the
vector field and a number for the ghost.  We record `W` as the family of vectors
`W(ℓ, ξ)_ρσ = (W_κ(ℓ, ξ)_ρσ)_κ ∈ ℝ^d`, `ρ, σ` the indices of the fibre.  With
`p̂_μ = 2 sin(p_μ/2)` (`latticeMomentum`):

* the ghost operator `D_Uᵀ D_U` at `U = e^{ib}`,
  `(D_U ω)_μ(x) = ω(x) - ω(x + e_μ) - i[b_μ(x), ω(x)] + O(b²)` in the chart `X ↦ U e^{iX}`:
  `W(ℓ, ξ) = (2ℓ + ξ)^` (`ghostVertexSymbol`);
* the vector operator `M̃ = 𝐇̃ + Ď Ďᵀ` in the chart `X̃ ↦ e^{i(b + X̃)}`, with the cubic part
  `Σ_p ⟨(dΞ)_p, (i/2)[Ξ, Ξ]_p⟩` of the Wilson action and
  `(Ď ω)_μ(x) = ω(x) - ω(x + e_μ) - (i/2)[b_μ(x), ω(x) + ω(x + e_μ)] + O(b²)`:
  `W(ℓ, ξ)_ρσ = δ_ρσ cos(ξ_ρ/2) (2ℓ + ξ)^ + 2 cos(ℓ_ρ/2) cos((ℓ + ξ)_σ/2) (ξ̂_ρ e_σ - ξ̂_σ e_ρ)`
  (`vectorVertexSymbol`).

Their linear parts are the convective vertex `δ_ρσ (2ℓ + ξ)_κ` and the magnetic vertex
`2 (ξ_ρ δ_σκ - ξ_σ δ_ρκ)` of the continuum operators `-D_b² · 1 - 2i ad F_b` and `-D_b²`
(`S-lem:naive-continuum`; `S-lem:angular-coefficient`, step "Continuum vertices").  The source does
not write the lattice vertices out; the formulas above are our evaluation of `S-eq:vertex-symbols`
on the operators of the source (implementation notes).

## Main definitions

* `latticeMomentum p`: `p̂ = (2 sin(p_μ/2))_μ`, with `|p̂|² = s(p)` (`norm_latticeMomentum_sq`).
* `ghostVertexSymbol`, `vectorVertexSymbol`, their linear parts `ghostVertexLinear`,
  `vectorVertexLinear`, and their numerators `ghostBubbleNumerator`, `vectorBubbleNumerator`.

## Main statements

* `isLatticeBubbleNumerator_ghostBubbleNumerator`: the ghost numerator has the quadratic part
  `conv = (2ℓ + ξ)_κ (2ℓ + ξ)_λ`.
* `isLatticeBubbleNumerator_vectorBubbleNumerator`: the vector numerator has the quadratic part
  `d · conv + mag`, `mag = 8 (|ξ|² δ - ξξ)` (`S-lem:angular-coefficient`, step "Traces": "for the
  convective part of the vector field, four times that of the ghost; for the mixed part, zero …;
  and for the magnetic part `8 (|ξ|² δ_μν - ξ_μ ξ_ν) B_μν`").

## Implementation notes

* **The computation of the vertices.**  For the ghost, `D₀ e_ℓ = -v̌(ℓ) e_ℓ` with
  `v̌_μ(ℓ) = 2i sin(ℓ_μ/2)`, and the term of first order maps `e_ℓ` to `e_{ℓ+ξ}` with the factor
  `-i e^{-iℓ_μ/2} ad β_μ`; so `v¹_gh = Σ_μ [2 sin((ℓ + ξ)_μ/2) e^{-iℓ_μ/2} +
  2 sin(ℓ_μ/2) e^{i(ℓ + ξ)_μ/2}] ad β_μ = Σ_μ 2 sin(ℓ_μ + ξ_μ/2) ad β_μ`.  For the vector field the
  cubic part of the plaquette action is `½ Σ_p Σ_{a<b<c} ⟨Y_a, i[Y_b, Y_c]⟩` with the signed bond
  variables `Y = (Ξ_μ(x), Ξ_ν(x + e_μ), -Ξ_μ(x + e_ν), -Ξ_ν(x))`, and `𝐇̃₁[b]` is its third
  derivative in the direction `b`.  These formulas are our evaluation of `S-eq:vertex-symbols`:
  they were checked by a symbolic computation and confirmed independently in review, from the
  source's conventions for the plaquette (Baker–Campbell–Hausdorff), for `Ď` and for the gauge
  action, not in Lean; the fibres of the Lean operators at `U = 1` and their derivatives are not
  yet identified with these symbols (`exists_isTorusSymbolOf_bareFeynmanGaugeIntegrand` is the
  first step).
* **Dependence on the conventions.**  The statements that use the vertices depend on them only
  through their linear parts, the continuum vertices of the source: by the infrared lemma, a
  change of the numerator that keeps its quadratic part changes `I(ξ) - I(0)` by `O(|ξ|²)` only.
  So an equivalent convention for the charts, which changes the vertices at higher order, changes
  nothing in `bareSymbol_sub_feynmanBubbles_isBigO`.
* **The fibre.**  `W(ℓ + ξ, -ξ)_σρ = W(ℓ, ξ)_ρσ` (`ghostVertexSymbol_add_neg`,
  `vectorVertexSymbol_add_neg`): the vertex is Hermitian, `v¹(ℓ + ξ, -ξ)[β̄] = v¹(ℓ, ξ)[β]^*`, and
  the numerator is the Gram form `Σ_ρσ W_ρσ W_ρσᵀ` of the vertex.
* **Dimension.**  Everything is stated on `EuclideanSpace ℝ ι` for every finite `ι`; the source
  has `ι = Fin 4`, where `d · conv = 4 · conv`.

## References

* Supplement `S-eq:vertex-symbols`, `S-lem:naive-continuum`, `S-eq:bubble`,
  `S-lem:angular-coefficient` (steps "Continuum vertices" and "Traces"), `S-lem:infrared`.
-/

@[expose] public section

open Filter Asymptotics Matrix
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The lattice momentum -/

section LatticeMomentum

variable {ι : Type*}

/-- **The lattice momentum** `p̂ = (2 sin(p_μ/2))_μ`: the symbol of the lattice gradient in the
midpoint phases is `v̌(p) = i p̂` (Supplement, the remark after `S-lem:angular-coefficient`), and
`|p̂|² = s(p)` is the symbol of the lattice Laplacian. -/
def latticeMomentum (p : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun μ ↦ 2 * Real.sin (p μ / 2)

@[simp]
theorem latticeMomentum_apply (p : EuclideanSpace ℝ ι) (μ : ι) :
    latticeMomentum p μ = 2 * Real.sin (p μ / 2) :=
  rfl

@[simp]
theorem latticeMomentum_neg (p : EuclideanSpace ℝ ι) :
    latticeMomentum (-p) = -latticeMomentum p := by
  ext μ
  simp [neg_div, Real.sin_neg]

variable [Fintype ι]

theorem contDiff_latticeMomentum {n : WithTop ℕ∞} :
    ContDiff ℝ n (latticeMomentum : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) := by
  have h : ContDiff ℝ n fun p : EuclideanSpace ℝ ι ↦ fun μ ↦ 2 * Real.sin (p μ / 2) :=
    contDiff_pi.2 fun μ ↦ contDiff_const.mul (Real.contDiff_sin.comp
      (((EuclideanSpace.proj μ : EuclideanSpace ℝ ι →L[ℝ] ℝ).contDiff).div_const 2))
  exact (EuclideanSpace.equiv ι ℝ).symm.contDiff.comp h

/-- `|p̂| ≤ |p|`, from `|sin x| ≤ |x|`. -/
theorem norm_latticeMomentum_le (p : EuclideanSpace ℝ ι) : ‖latticeMomentum p‖ ≤ ‖p‖ :=
  PiLp.norm_le_norm_of_forall_norm_apply_le fun μ ↦ by
    rw [latticeMomentum_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_two]
    have := Real.abs_sin_le_abs (x := p μ / 2)
    rw [abs_div, abs_two] at this
    linarith

/-- **The lattice momentum is the momentum up to `O(|p|³)`**: `|p̂ - p| ≤ |p|³/24`. -/
theorem norm_latticeMomentum_sub_le (p : EuclideanSpace ℝ ι) :
    ‖latticeMomentum p - p‖ ≤ ‖p‖ ^ 3 / 24 := by
  have h : ‖latticeMomentum p - p‖ ≤ ‖(‖p‖ ^ 2 / 24) • p‖ :=
    PiLp.norm_le_norm_of_forall_norm_apply_le fun μ ↦ by
      have hμ : |p μ| ≤ ‖p‖ := by simpa using PiLp.norm_apply_le p μ
      rw [PiLp.sub_apply, PiLp.smul_apply, latticeMomentum_apply, Real.norm_eq_abs,
        Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_nonneg (a := ‖p‖ ^ 2 / 24) (by positivity)]
      refine (Real.abs_two_mul_sin_half_sub_le _).trans ?_
      have h2 : |p μ| ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hμ 2
      calc |p μ| ^ 3 / 24 = |p μ| ^ 2 / 24 * |p μ| := by ring
        _ ≤ ‖p‖ ^ 2 / 24 * |p μ| := by gcongr
  refine h.trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  ring

/-- **The lattice momentum squared is the symbol of the lattice Laplacian**: `|p̂|² = s(p)`, with
`s = MomentumSymbols.Del0` the denominator of the lattice bubbles (`latticeBubble`). -/
theorem norm_latticeMomentum_sq (p : EuclideanSpace ℝ (Fin 4)) :
    ‖latticeMomentum p‖ ^ 2 = MomentumSymbols.Del0 p.ofLp := by
  rw [EuclideanSpace.norm_sq_eq, MomentumSymbols.Del0]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [MomentumSymbols.norm_exp_sub_one, latticeMomentum_apply, Real.norm_eq_abs, abs_mul, abs_two]

end LatticeMomentum

/-! ### The ghost vertex -/

section Ghost

variable {ι : Type*}

/-- **The ghost vertex symbol** (Supplement `S-eq:vertex-symbols` for the ghost operator
`D_Uᵀ D_U` at `U = e^{ib}`): `v¹_gh(ℓ, ξ)[β] = Σ_κ 2 sin(ℓ_κ + ξ_κ/2) ad β_κ`, recorded as the
vector `(2ℓ + ξ)^` of the coefficients of `ad β_κ` (module docstring). -/
def ghostVertexSymbol (ℓ ξ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  latticeMomentum ((2 : ℝ) • ℓ + ξ)

/-- `W(ℓ, ξ)_ν = 2 sin(ℓ_ν + ξ_ν/2)`. -/
theorem ghostVertexSymbol_apply (ℓ ξ : EuclideanSpace ℝ ι) (ν : ι) :
    ghostVertexSymbol ℓ ξ ν = 2 * Real.sin (ℓ ν + ξ ν / 2) := by
  simp only [ghostVertexSymbol, latticeMomentum_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring_nf

/-- The ghost vertex is Hermitian: `W(ℓ + ξ, -ξ) = W(ℓ, ξ)`. -/
theorem ghostVertexSymbol_add_neg (ℓ ξ : EuclideanSpace ℝ ι) :
    ghostVertexSymbol (ℓ + ξ) (-ξ) = ghostVertexSymbol ℓ ξ := by
  rw [ghostVertexSymbol, ghostVertexSymbol, smul_add, two_smul ℝ ξ]
  congr 1
  abel

/-- The ghost vertex is odd (Supplement `S-lem:naive-continuum`). -/
theorem ghostVertexSymbol_neg_neg (ℓ ξ : EuclideanSpace ℝ ι) :
    ghostVertexSymbol (-ℓ) (-ξ) = -ghostVertexSymbol ℓ ξ := by
  rw [ghostVertexSymbol, ghostVertexSymbol, smul_neg, ← neg_add, latticeMomentum_neg]

variable [Fintype ι]

/-- **The linear part of the ghost vertex**, the convective vertex `(2ℓ + ξ)_κ` of the continuum
operator `-D_b²` (Supplement `S-lem:naive-continuum`; `S-lem:angular-coefficient`, step
"Continuum vertices"). -/
def ghostVertexLinear : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (2 : ℝ) • ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _

@[simp]
theorem ghostVertexLinear_apply (q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ghostVertexLinear q = (2 : ℝ) • q.1 + q.2 :=
  rfl

/-- **The ghost vertex is its linear part up to `O(|(ℓ, ξ)|³)`**:
`|W(ℓ, ξ) - (2ℓ + ξ)| ≤ (27/24) |(ℓ, ξ)|³`. -/
theorem norm_ghostVertexSymbol_sub_le (q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    ‖ghostVertexSymbol q.1 q.2 - ghostVertexLinear q‖ ≤ 27 / 24 * ‖q‖ ^ 3 := by
  have hy : ‖(2 : ℝ) • q.1 + q.2‖ ≤ 3 * ‖q‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_two]
    linarith [norm_fst_le q, norm_snd_le q]
  refine (norm_latticeMomentum_sub_le _).trans ?_
  have := pow_le_pow_left₀ (norm_nonneg _) hy 3
  linarith

variable [DecidableEq ι]

/-- **The ghost numerator** (Supplement `S-eq:bubble` for the ghost):
`N(ℓ, ξ)_κλ = (2ℓ + ξ)^_κ (2ℓ + ξ)^_λ` (`ghostBubbleNumerator_apply`). -/
def ghostBubbleNumerator : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → Matrix ι ι ℂ :=
  vertexNumerator fun ℓ ξ (_ _ : Unit) ↦ ghostVertexSymbol ℓ ξ

theorem ghostBubbleNumerator_apply (ℓ ξ : EuclideanSpace ℝ ι) :
    ghostBubbleNumerator ℓ ξ =
      realOuterBilin ι (ghostVertexSymbol ℓ ξ) (ghostVertexSymbol ℓ ξ) := by
  simp [ghostBubbleNumerator, vertexNumerator, ghostVertexSymbol_add_neg]

/-- **The ghost numerator is a numerator of the infrared lemma with the convective quadratic
part** `(2ℓ + ξ)_κ (2ℓ + ξ)_λ` (Supplement `S-eq:bubble`; `S-lem:angular-coefficient`, step
"Traces": "for the ghost, `(2ℓ + ξ)_μ (2ℓ + ξ)_ν B_μν`"). -/
theorem isLatticeBubbleNumerator_ghostBubbleNumerator :
    IsLatticeBubbleNumerator (ghostBubbleNumerator (ι := ι))
      (BubbleNumerator.convective (realOuterBilin ι)) := by
  refine isLatticeBubbleNumerator_vertexNumerator (fun _ _ ↦ ghostVertexLinear)
    (fun _ _ ↦ ?_) (fun ℓ ξ _ _ ↦ ghostVertexSymbol_neg_neg ℓ ξ) (fun _ _ ↦ ?_) fun ℓ ξ ↦ ?_
  · exact contDiff_latticeMomentum.comp (by fun_prop)
  · refine IsBigO.of_bound (27 / 24) ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ ι × _) one_pos] with q hq
    rw [mem_closedBall_zero_iff] at hq
    refine (norm_ghostVertexSymbol_sub_le q).trans ?_
    rw [norm_pow, norm_norm, pow_succ]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hq) (by norm_num)
  · simp only [BubbleNumerator.convective_apply, ghostVertexLinear_apply, Finset.univ_unique,
      Finset.sum_singleton]
    congr 2
    module

end Ghost

/-! ### The vector vertex -/

section Vector

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The magnetic vertex** `x_ρ e_σ - x_σ e_ρ` (Supplement `S-lem:angular-coefficient`, step
"Continuum vertices": `W_νμ = 2 ad(ξ_ν b̂_μ - ξ_μ b̂_ν)`), as the vector of the coefficients of
`ad β_κ` in the entry `(ρ, σ)` of the fibre: `(x_ρ δ_σκ - x_σ δ_ρκ)_κ`. -/
def magneticVertex (ρ σ : ι) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (EuclideanSpace.proj ρ).smulRight (EuclideanSpace.single σ 1) -
    (EuclideanSpace.proj σ).smulRight (EuclideanSpace.single ρ 1)

@[simp]
theorem magneticVertex_apply (ρ σ : ι) (x : EuclideanSpace ℝ ι) :
    magneticVertex ρ σ x =
      x ρ • EuclideanSpace.single σ 1 - x σ • EuclideanSpace.single ρ 1 :=
  rfl

@[simp]
theorem magneticVertex_self (ρ : ι) : magneticVertex ρ ρ = 0 := by
  ext1 x
  simp

theorem magneticVertex_swap (ρ σ : ι) (x : EuclideanSpace ℝ ι) :
    magneticVertex σ ρ x = -magneticVertex ρ σ x := by
  simp

theorem norm_magneticVertex_apply_le (ρ σ : ι) (x : EuclideanSpace ℝ ι) :
    ‖magneticVertex ρ σ x‖ ≤ 2 * ‖x‖ := by
  rw [magneticVertex_apply]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul, PiLp.norm_single, norm_one, mul_one]
  linarith [PiLp.norm_apply_le x ρ, PiLp.norm_apply_le x σ]

/-- **The trace of the square of the magnetic vertex** (Supplement `S-lem:angular-coefficient`,
step "Traces": `Σ_μν |ξ_μ b̂_ν - ξ_ν b̂_μ|² = 2 (|ξ|² δ_μν - ξ_μ ξ_ν) B_μν`): for every bilinear
map `B`, `Σ_ρσ B(m_ρσ(x), m_ρσ(x)) = 2 (|x|² tr B - B(x, x))`. -/
theorem sum_apply_magneticVertex_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] V) (x : EuclideanSpace ℝ ι) :
    ∑ ρ, ∑ σ, B (magneticVertex ρ σ x) (magneticVertex ρ σ x) =
      (2 : ℝ) • transverseForm B x x := by
  set e : ι → EuclideanSpace ℝ ι := fun ρ ↦ EuclideanSpace.single ρ 1
  have hx : ∑ ρ, x ρ • e ρ = x := by
    simpa [e] using (EuclideanSpace.basisFun ι ℝ).sum_repr x
  have hn : ∑ ρ, x ρ ^ 2 = ‖x‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq]
  have hB : ∑ ρ, ∑ σ, (x ρ * x σ) • B (e σ) (e ρ) = B x x := by
    conv_rhs => rw [← hx]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
      Finset.smul_sum, smul_smul]
  have hB' : ∑ ρ, ∑ σ, (x ρ * x σ) • B (e ρ) (e σ) = B x x := by
    rw [Finset.sum_comm, ← hB]
    simp only [mul_comm]
  have htr : ∑ ρ, ∑ σ, x ρ ^ 2 • B (e σ) (e σ) = ‖x‖ ^ 2 • B.bilinTrace := by
    rw [ContinuousLinearMap.bilinTrace_eq_sum_single, ← hn, Finset.sum_smul]
    simp only [Finset.smul_sum, e]
  have htr' : ∑ ρ, ∑ σ, x σ ^ 2 • B (e ρ) (e ρ) = ‖x‖ ^ 2 • B.bilinTrace := by
    rw [Finset.sum_comm, htr]
  have h (ρ σ : ι) : B (magneticVertex ρ σ x) (magneticVertex ρ σ x) =
      x ρ ^ 2 • B (e σ) (e σ) + x σ ^ 2 • B (e ρ) (e ρ) -
        ((x ρ * x σ) • B (e σ) (e ρ) + (x ρ * x σ) • B (e ρ) (e σ)) := by
    simp only [magneticVertex_apply, map_sub, map_smul, _root_.sub_apply,
      _root_.smul_apply, e]
    module
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, htr, htr', hB, hB',
    transverseForm_apply, real_inner_self_eq_norm_sq]
  module

/-- **The vector vertex symbol** (Supplement `S-eq:vertex-symbols` for the vector operator
`M̃ = 𝐇̃ + Ď Ďᵀ`): in the entry `(ρ, σ)` of the fibre, the vector of the coefficients of `ad β_κ`
is `δ_ρσ cos(ξ_ρ/2) (2ℓ + ξ)^ + 2 cos(ℓ_ρ/2) cos((ℓ + ξ)_σ/2) (ξ̂_ρ e_σ - ξ̂_σ e_ρ)`: two terms,
the lattice convective vertex (the ghost vertex on the diagonal of the fibre, with the factor
`cos(ξ_ρ/2)`) and the lattice magnetic vertex (module docstring). -/
def vectorVertexSymbol (ℓ ξ : EuclideanSpace ℝ ι) (ρ σ : ι) : EuclideanSpace ℝ ι :=
  (if ρ = σ then Real.cos (ξ ρ / 2) • ghostVertexSymbol ℓ ξ else 0) +
    (2 * Real.cos (ℓ ρ / 2) * Real.cos ((ℓ + ξ) σ / 2)) • magneticVertex ρ σ (latticeMomentum ξ)

/-- The vector vertex is Hermitian: `W(ℓ + ξ, -ξ)_σρ = W(ℓ, ξ)_ρσ`. -/
theorem vectorVertexSymbol_add_neg (ℓ ξ : EuclideanSpace ℝ ι) (ρ σ : ι) :
    vectorVertexSymbol (ℓ + ξ) (-ξ) σ ρ = vectorVertexSymbol ℓ ξ ρ σ := by
  unfold vectorVertexSymbol
  simp only [ghostVertexSymbol_add_neg, latticeMomentum_neg, map_neg, magneticVertex_swap σ ρ,
    add_neg_cancel_right]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· • ·) (by ring) rfl)
  by_cases h : ρ = σ
  · subst h
    simp [neg_div, Real.cos_neg]
  · simp [h, Ne.symm h]

/-- The vector vertex is odd (Supplement `S-lem:naive-continuum`). -/
theorem vectorVertexSymbol_neg_neg (ℓ ξ : EuclideanSpace ℝ ι) (ρ σ : ι) :
    vectorVertexSymbol (-ℓ) (-ξ) ρ σ = -vectorVertexSymbol ℓ ξ ρ σ := by
  unfold vectorVertexSymbol
  rw [ghostVertexSymbol_neg_neg, latticeMomentum_neg, map_neg, neg_add]
  congr 1
  · split_ifs <;> simp [neg_div, Real.cos_neg]
  · simp only [← neg_add, PiLp.neg_apply, neg_div, Real.cos_neg, smul_neg]

/-- **The linear part of the vector vertex**, `δ_ρσ (2ℓ + ξ) + 2 (ξ_ρ e_σ - ξ_σ e_ρ)`: the
convective and magnetic vertices of the continuum operator `-D_b² · 1 - 2i ad F_b` (Supplement
`S-lem:naive-continuum`; `S-lem:angular-coefficient`, step "Continuum vertices"). -/
def vectorVertexLinear (ρ σ : ι) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (if ρ = σ then ghostVertexLinear else 0) +
    (2 : ℝ) • (magneticVertex ρ σ ∘L ContinuousLinearMap.snd ℝ _ _)

theorem vectorVertexLinear_apply (ρ σ : ι) (q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    vectorVertexLinear ρ σ q =
      (if ρ = σ then (2 : ℝ) • q.1 + q.2 else 0) + (2 : ℝ) • magneticVertex ρ σ q.2 := by
  simp only [vectorVertexLinear, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']
  split_ifs <;> simp

/-- `|c v - w| ≤ |c - 1| |v| + |v - w|`. -/
private theorem norm_smul_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ)
    (v w : E) : ‖c • v - w‖ ≤ |c - 1| * ‖v‖ + ‖v - w‖ := by
  rw [show c • v - w = (c - 1) • v + (v - w) by rw [sub_smul, one_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]

/-- **The vector vertex is its linear part up to `O(|(ℓ, ξ)|³)`**:
`|W(ℓ, ξ)_ρσ - L(ℓ, ξ)_ρσ| ≤ 5 |(ℓ, ξ)|³`. -/
theorem norm_vectorVertexSymbol_sub_le (q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
    (ρ σ : ι) : ‖vectorVertexSymbol q.1 q.2 ρ σ - vectorVertexLinear ρ σ q‖ ≤ 5 * ‖q‖ ^ 3 := by
  obtain ⟨ℓ, ξ⟩ := q
  have hℓ : ‖ℓ‖ ≤ ‖(ℓ, ξ)‖ := norm_fst_le (ℓ, ξ)
  have hξ : ‖ξ‖ ≤ ‖(ℓ, ξ)‖ := norm_snd_le (ℓ, ξ)
  have hcoord {x : EuclideanSpace ℝ ι} (μ : ι) : |x μ| ≤ ‖x‖ := by
    simpa using PiLp.norm_apply_le x μ
  set r := ‖(ℓ, ξ)‖
  have hr : 0 ≤ r := norm_nonneg _
  -- the magnetic part: `|2 c c' m(ξ̂) - 2 m(ξ)| ≤ 4 |c c' ξ̂ - ξ| ≤ (8/3) r³`
  set c := Real.cos (ℓ ρ / 2)
  set c' := Real.cos ((ℓ + ξ) σ / 2)
  have hc : |c - 1| ≤ r ^ 2 / 8 := by
    refine (Real.abs_cos_sub_one_le _).trans ?_
    have := pow_le_pow_left₀ (abs_nonneg _) ((hcoord ρ).trans hℓ) 2
    rw [sq_abs] at this
    linarith
  have hc' : |c' - 1| ≤ r ^ 2 / 2 := by
    refine (Real.abs_cos_sub_one_le _).trans ?_
    have h₂ : |(ℓ + ξ) σ| ≤ 2 * r := (hcoord σ).trans ((norm_add_le _ _).trans (by linarith))
    have := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
    rw [sq_abs] at this
    linarith
  have hcc : |c * c' - 1| ≤ r ^ 2 / 8 + r ^ 2 / 2 := by
    rw [show c * c' - 1 = c * (c' - 1) + (c - 1) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ hc |>.trans_eq (add_comm _ _))
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _) |>.trans hc'
  have hz : ‖(c * c') • latticeMomentum ξ - ξ‖ ≤ 2 / 3 * r ^ 3 := by
    refine (norm_smul_sub_le _ _ _).trans ?_
    have h₁ := mul_le_mul hcc ((norm_latticeMomentum_le ξ).trans hξ) (norm_nonneg _)
      (by positivity)
    have h₂ := (norm_latticeMomentum_sub_le ξ).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hξ 3) (by norm_num))
    nlinarith
  have hmag : ‖(2 * c * c') • magneticVertex ρ σ (latticeMomentum ξ) -
      (2 : ℝ) • magneticVertex ρ σ ξ‖ ≤ 8 / 3 * r ^ 3 := by
    rw [show (2 * c * c') • magneticVertex ρ σ (latticeMomentum ξ) -
        (2 : ℝ) • magneticVertex ρ σ ξ =
        (2 : ℝ) • magneticVertex ρ σ ((c * c') • latticeMomentum ξ - ξ) by
      rw [map_sub, map_smul, smul_sub, smul_smul, mul_assoc]]
    rw [norm_smul, Real.norm_two]
    nlinarith [norm_magneticVertex_apply_le ρ σ ((c * c') • latticeMomentum ξ - ξ)]
  -- the convective part: `|cos(ξ_ρ/2) (2ℓ + ξ)^ - (2ℓ + ξ)| ≤ (3/2) r³`
  have hconv : ‖Real.cos (ξ ρ / 2) • ghostVertexSymbol ℓ ξ - ((2 : ℝ) • ℓ + ξ)‖ ≤
      3 / 2 * r ^ 3 := by
    have hy : ‖(2 : ℝ) • ℓ + ξ‖ ≤ 3 * r := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_two]
      linarith
    have hc₀ : |Real.cos (ξ ρ / 2) - 1| ≤ r ^ 2 / 8 := by
      refine (Real.abs_cos_sub_one_le _).trans ?_
      have := pow_le_pow_left₀ (abs_nonneg _) ((hcoord ρ).trans hξ) 2
      rw [sq_abs] at this
      linarith
    refine (norm_smul_sub_le _ _ _).trans ?_
    have h₁ := mul_le_mul hc₀ ((norm_latticeMomentum_le _).trans hy) (norm_nonneg _)
      (by positivity)
    have h₂ := (norm_latticeMomentum_sub_le ((2 : ℝ) • ℓ + ξ)).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hy 3) (by norm_num))
    rw [ghostVertexSymbol]
    nlinarith
  rw [vectorVertexSymbol, vectorVertexLinear_apply,
    show ∀ a b a' b' : EuclideanSpace ℝ ι, a + b - (a' + b') = (a - a') + (b - b') by
      intros; abel]
  refine (norm_add_le _ _).trans ?_
  split_ifs
  · nlinarith
  · rw [sub_zero, norm_zero]
    nlinarith

/-- **The vector numerator** (Supplement `S-eq:bubble` for the vector field):
`N(ℓ, ξ) = Σ_ρσ W(ℓ, ξ)_ρσ W(ℓ, ξ)_ρσᵀ` (`vectorBubbleNumerator_apply`). -/
def vectorBubbleNumerator : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → Matrix ι ι ℂ :=
  vertexNumerator vectorVertexSymbol

theorem vectorBubbleNumerator_apply (ℓ ξ : EuclideanSpace ℝ ι) :
    vectorBubbleNumerator ℓ ξ = ∑ ρ, ∑ σ,
      realOuterBilin ι (vectorVertexSymbol ℓ ξ ρ σ) (vectorVertexSymbol ℓ ξ ρ σ) := by
  simp [vectorBubbleNumerator, vertexNumerator, vectorVertexSymbol_add_neg]

/-- **The vector numerator is a numerator of the infrared lemma with the quadratic part
`d · conv + mag`** (Supplement `S-eq:bubble`; `S-lem:angular-coefficient`, step "Traces": "for
the convective part of the vector field, four times that of the ghost; for the mixed part, zero,
because the trace of `W` over the vector index is `Σ_ν W_νν = 0`; and for the magnetic part,
`4 Σ_μν |ξ_μ b̂_ν - ξ_ν b̂_μ|² = 8 (|ξ|² δ_μν - ξ_μ ξ_ν) B_μν`"), `d` the number of components,
`4` in the source. -/
theorem isLatticeBubbleNumerator_vectorBubbleNumerator :
    IsLatticeBubbleNumerator (vectorBubbleNumerator (ι := ι))
      ((Fintype.card ι : ℝ) • BubbleNumerator.convective (realOuterBilin ι) +
        BubbleNumerator.magnetic (realOuterBilin ι)) := by
  refine isLatticeBubbleNumerator_vertexNumerator vectorVertexLinear (fun ρ σ ↦ ?_)
    vectorVertexSymbol_neg_neg (fun ρ σ ↦ ?_) fun ℓ ξ ↦ ?_
  · have hp : ContDiff ℝ 3 fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        latticeMomentum q.2 := contDiff_latticeMomentum.comp contDiff_snd
    have hg : ContDiff ℝ 3 fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ghostVertexSymbol q.1 q.2 := contDiff_latticeMomentum.comp (by fun_prop)
    have hcoord (μ : ι) : ContDiff ℝ 3 fun x : EuclideanSpace ℝ ι ↦ x μ :=
      (EuclideanSpace.proj μ : EuclideanSpace ℝ ι →L[ℝ] ℝ).contDiff
    have hc (μ : ι) {g : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
        (hg : ContDiff ℝ 3 g) : ContDiff ℝ 3 fun q ↦ Real.cos (g q μ / 2) :=
      Real.contDiff_cos.comp (((hcoord μ).comp hg).div_const 2)
    unfold vectorVertexSymbol
    refine ContDiff.add ?_ ?_
    · split_ifs
      · exact (hc ρ contDiff_snd).smul hg
      · exact contDiff_const
    · exact ((contDiff_const.mul (hc ρ contDiff_fst)).mul
        (hc σ (contDiff_fst.add contDiff_snd))).smul ((magneticVertex ρ σ).contDiff.comp hp)
  · refine IsBigO.of_bound 5 ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : EuclideanSpace ℝ ι × _) one_pos] with q hq
    rw [mem_closedBall_zero_iff] at hq
    refine (norm_vectorVertexSymbol_sub_le q ρ σ).trans ?_
    rw [norm_pow, norm_norm, pow_succ]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hq) (by norm_num)
  · have hL (ρ σ : ι) : vectorVertexLinear σ ρ (ℓ + ξ, -ξ) = vectorVertexLinear ρ σ (ℓ, ξ) := by
      rw [vectorVertexLinear_apply, vectorVertexLinear_apply, map_neg, magneticVertex_swap,
        neg_neg]
      congr 1
      by_cases h : ρ = σ
      · subst h
        simp only [ite_true]
        module
      · simp [h, Ne.symm h]
    have hterm (ρ σ : ι) :
        realOuterBilin ι (vectorVertexLinear ρ σ (ℓ, ξ)) (vectorVertexLinear ρ σ (ℓ, ξ)) =
          (if ρ = σ then realOuterBilin ι ((2 : ℝ) • ℓ + ξ) ((2 : ℝ) • ℓ + ξ) else 0) +
            (4 : ℝ) • realOuterBilin ι (magneticVertex ρ σ ξ) (magneticVertex ρ σ ξ) := by
      rw [vectorVertexLinear_apply]
      by_cases h : ρ = σ
      · subst h
        simp
      · simp only [h, ite_false, zero_add, map_smul, _root_.smul_apply, smul_smul]
        norm_num
    simp only [hL, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, ← Finset.smul_sum, sum_apply_magneticVertex_apply,
      BubbleNumerator.coe_add, BubbleNumerator.coe_smul, Pi.add_apply, Pi.smul_apply,
      BubbleNumerator.convective_apply, BubbleNumerator.magnetic_apply, smul_smul]
    rw [Nat.cast_smul_eq_nsmul]
    norm_num

end Vector

end CoreLean.WilsonLoop
