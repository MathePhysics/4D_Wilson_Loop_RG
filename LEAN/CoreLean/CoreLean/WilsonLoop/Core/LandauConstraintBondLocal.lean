module

public import CoreLean.WilsonLoop.Core.LandauConstraintMap
public import CoreLean.WilsonLoop.Core.RelativeAverageBondLocal

/-!
# The constraint map is a decimated bond-local map

Supplement `S-sec:symbols` ("Symbols"), `S-lem:top-taylor` (i); Core `prop:relative-average`(i),
(viii).  The constraint map `F₁(X) = L^{2(n+1)} a₀ 𝖷(a₀⁻¹X)` of the step `n + 1`
(`ZeroCouplingSetting.chainConstraintMap`) reads, at the bond `(μ, y)` of the top lattice
`T^{(n+1)}`, the fine field `X` at a fixed finite set of slots `(κ_j, ι(y) + w_j)`, `ι` the
inclusion `y ↦ L^{n+1}y` of `T^{(n+1)}` in the fine lattice, through coefficients which are the
same on every torus of the chain and analytic at `0`: at `1` the relative average `𝖷` at a bond of
the top layer is `a_c⁻¹` times the dimensionless form `B^{(n+1)}` of the sequence
(`RetainedGauge.scaledRelativeAverage_eq_remMap`), the `(n + 1)`-fold composite of the relative
averages of one step, which has one stencil for all the tori (`isStencilOf_bseqStencil`).  This
is the form in which the bilinear symbol of `D²F₁(0)` is read off
(`hasBlochFibreSymbol₂Along_complexFDeriv₂_of_isDecimatedBondLocalMap`).

## Main statements

* `ZeroCouplingSetting.exists_isStencilOf_chainConstraintMap`: `F₁` has one stencil
  for all the tori of the chain, analytic at `0` and vanishing there.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-lem:top-taylor` (i).
* Core (`BALABAN_CORE.tex`) `prop:relative-average`(i), (viii), `thm:background-field`(ii).
-/

@[expose] public section

open AddAction

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

attribute [local instance] AddAction.prodSnd

/-- **The constraint map is a decimated bond-local map** (Supplement `S-sec:symbols`, "Symbols";
Core `prop:relative-average`(viii), "One function for all scales"): for the step `n + 1` there is
a stencil `σ` (`BondLocalMapStencil`), of class `C^ω` at `0` and vanishing there, such that on every
torus `𝕋_m` of the chain, `F₁(X)` at the bond `(μ, y)` of `T^{(n+1)}` is
`C_μ((X(κ_j, ι(y) + w_j))_j)`, with `ι` scaling the integer offsets by `L^{n+1}` and fixing the
origin (`BondLocalMapStencil.IsStencilOf`).

At a bond of the top layer the relative average at `1` is `a_c⁻¹ B^{(n+1)}`
(`RetainedGauge.scaledRelativeAverage_eq_remMap`), and `B^{(n+1)}` has one stencil for all the
tori (`isStencilOf_bseqStencil`).  The factors `a₀` of the fine form cancel, the bond of the top
layer is read at its own coordinates (`DomainSeq.crd_emb_centre`), and the stencil is that of
`B^{(n+1)}` after the values in `M_N(ℂ)` of the fields of `𝔤` (`BondLocalMapStencil.precomp`),
followed by `v ↦ L^{2(n+1)} Π_𝔤(a₀ a_c⁻¹ v)` (`BondLocalMapStencil.map`). -/
theorem exists_isStencilOf_chainConstraintMap (n : ℕ) :
    ∃ σ : BondLocalMapStencil (Fin 4 × Unit) (LieSpace G.lieInput_of_compactSpace)
      (LieSpace G.lieInput_of_compactSpace),
      σ.IsRegular ⊤ ∧ ∀ m, σ.IsStencilOf ((L ^ (n + 1) : ℕ) : ℤ) (P.chainConstraintMap n m) := by
  set c₂ : ℂ := ((Lattices.eta L (n + 1) : ℝ) : ℂ) * ((Lattices.sp L (n + 1) (n + 1) : ℝ) : ℂ)⁻¹
  -- the map `v ↦ L^{2(n+1)} Π_𝔤(c₂ v)` of the values of `B^{(n+1)}`
  set φ : Matrix (Fin N) (Fin N) ℂ → LieSpace G.lieInput_of_compactSpace :=
    fun v ↦ (((L ^ (2 * (n + 1)) : ℕ) : ℝ)) • LieSpace.proj G.lieInput_of_compactSpace (c₂ • v)
  have hφ : ContDiff ℝ ⊤ φ :=
    (((LinearMap.toContinuousLinearMap (LieSpace.proj G.lieInput_of_compactSpace)).contDiff).comp
      (contDiff_const_smul c₂)).const_smul _
  refine ⟨((bseqStencil ((L - 1) / 2) (n + 1)).precomp LieSpace.valL).map φ,
    ((isRegular_bseqStencil _ _).precomp _).map hφ.contDiffAt (by simp [φ]), fun m ↦ ?_⟩
  obtain ⟨ι, hι, hι₀, hF⟩ :=
    ((isStencilOf_bseqStencil (N := N) ((L - 1) / 2) (m := (P.chainScales n m).mT) (n + 1)
      le_rfl).precomp LieSpace.valL).map φ
  refine ⟨ι, ?_, hι₀, fun X y d ↦ ?_⟩
  · have hL : 2 * ((L - 1) / 2) + 1 = L :=
      (SequenceAverages.L_eq (P.chainTorus n m).toSeqDom).symm
    rwa [hL] at hι
  -- at a bond of the top layer, `F₁(X)` is `φ` of `B^{(n+1)}` at the matrices of `X`
  refine Eq.trans ?_ (hF X y d)
  simp only [FundamentalChart.prodSnd_equiv_apply, FundamentalChart.self_equiv_apply]
  set c := (P.chainTorus n m).toLBond (P.le_chainScales_k m le_rfl)
    (d.1, y.cast (Scales.cellNum_eq_nn (P.le_chainScales_k m le_rfl)).symm)
    (DomainSeq.mem_torus_layerBonds.2 rfl)
  rw [chainConstraintMap, WithLp.ofLp_smul, Pi.smul_apply, chainTopRows_apply, Pi.smul_apply,
    ← inv_smul_smul₀ (Complex.ofReal_ne_zero.2 (c.ac_pos).ne')
      (RetainedGauge.relativeAverage _ _ _ c), RetainedGauge.scaledRelativeAverage_eq_remMap,
    PairConcrete.remMap, smul_smul (PairConcrete.aC _) (PairConcrete.aC _)⁻¹,
    mul_inv_cancel₀ (PairConcrete.aC_ne _), one_smul]
  dsimp only [c, DomainSeq.toLBond]
  rw [DomainSeq.crd_emb_centre, Site.cast_cast, smul_smul]
  rfl

end ZeroCouplingSetting

end CoreLean.WilsonLoop
