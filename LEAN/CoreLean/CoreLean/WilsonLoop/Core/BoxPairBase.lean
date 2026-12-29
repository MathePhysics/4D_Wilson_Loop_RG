module

public import CoreLean.WilsonLoop.Core.BoxPairLabel
public import CoreLean.WilsonLoop.Core.BoxPairConfigNear
public import CoreLean.WilsonLoop.Core.ComplexComparison

/-!
# The objects of the box at a pair at two real centres

The functions `V^r_Λ[·]`, `U^r_0[·]` and `V_0[·]` of `def:box-pair` are formed about a gauge field
`V`.  At a real field `V' = e^{iB'}V` near `V` they are the objects of the box at `V'`: they do not
depend on the centre.  The remark after `def:box-pair` is the case `V' = V`
(`Core/BoxPairReal.lean`).

## Main statements

In the namespace `CoreLean.WilsonLoop.CubeTestParams`:

* `boxPairReference_congr`: `V_0[·]` depends on the background and on the configuration in `Λ_X`.
* `IsBoxPairCentre.boxPairBackground_eq_of_vary`: the backgrounds agree.
* `IsBoxPairCentre.boxPairConfig_eq_of_vary`: the configurations agree on the bonds of `X`.

## Implementation notes

The agreement is one of configurations, not of gauge orbits: the backgrounds are normalised on the
same tree, and both minimisers are in the axial gauge of the same sequence.

## References

* Core, `def:box-pair`, `prop:free-data`(iii), `prop:wilson-local-complex`, Step B, (B0).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo RetainedVariational PairConcrete WalkLocal SequenceIndex

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace CubeTestParams

variable {C : CubeSystem} {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {n : ℕ}
  {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)} {s : ℝ} {h : LatticeSymm (C.cellNum n)}
  {z z' : BoxPairCentre C n G} {B₃ B₃' : ℝ}

/-- **The reference field of the box at two centres** (Core, `def:box-pair`(iii), (iv)): it depends
on the pair only through the background and the values of `U^r_0[·]` on the bonds in `Λ_X`. -/
theorem boxPairReference_congr (hZ : C.IsFreeDataRegion n hn Z Λ)
    {W W' : Config N (C.cellNum n)}
    (hr : z.boxRadius = z'.boxRadius) (hb : z.bound = z'.bound)
    (hbg : P.boxPairBackground 𝔱 n hn Z Λ s h z W = P.boxPairBackground 𝔱 n hn Z Λ s h z' W')
    (hconf : ∀ b ∈ bondsIn Λ, P.boxPairConfig 𝔱 n hn Z Λ s h z W b.1 b.2 =
      P.boxPairConfig 𝔱 n hn Z Λ s h z' W' b.1 b.2) :
    P.boxPairReference 𝔱 n hn Z Λ s h z W = P.boxPairReference 𝔱 n hn Z Λ s h z' W' := by
  have hform : P.boxPairForm 𝔱 n hn Z Λ s h z W = P.boxPairForm 𝔱 n hn Z Λ s h z' W' := by
    rw [boxPairForm, boxPairForm, hr, hb]
    refine congrArg _ (ComplexData.toLayer_eq_toLayer_iff.2 fun j hj b hbj ↦ ?_)
    by_cases hbΛ : b ∈ C.bondsWithin j hj Λ
    · rw [ComplexData.piecewise_apply_of_mem hj hbΛ, ComplexData.piecewise_apply_of_mem hj hbΛ,
        Scales.complexAverages_of_le _ hj, Scales.complexAverages_of_le _ hj]
      exact Scales.complexAverage_congr fun c hc ↦ hconf c
        (bondsIn_mono (hZ.bondCells_subset hj (le_of_mem_layerBonds_freeSeq hbj) hbΛ) hc)
    · rw [ComplexData.piecewise_apply_of_notMem hj hbΛ,
        ComplexData.piecewise_apply_of_notMem hj hbΛ]
  rw [boxPairReference, boxPairReference, boxPairGauge, boxPairGauge, hform, hbg]

namespace IsBoxPairCentre

/-- **The background of the box about a centre at a real field near it** (Core, `def:box-pair`(i),
`prop:free-data`(iii)): at `V' = e^{iB'}V` on the bonds of `T^{(n)}` in `X` with no end in `Λ_X`,
with `B'` in the polydisc, it is the background `V^r_Λ` of the box at `V'`. -/
theorem boxPairBackground_eq_of_vary (H : P.IsBoxPairCentre 𝔱 n hn Z Λ s h z B₃)
    (H' : P.IsBoxPairCentre 𝔱 n hn Z Λ s h z' B₃) {B' : C.outerBonds n hn Z Λ → G.lie}
    (hB' : ∀ c, ‖(B' c : Matrix (Fin N) (Fin N) ℂ)‖ ≤ z.outerRadius)
    (hB₂ : ∀ c, ‖(B' c : Matrix (Fin N) (Fin N) ℂ)‖ < Real.log 2)
    (hz : z'.outer = GField.vary _ B' 1 z.outer) :
    P.boxPairBackground 𝔱 n hn Z Λ s h z z'.outer.toConfig =
      (P.boxBackground 𝔱 n hn Z Λ s h z'.outer).toConfig := by
  have hO := H'.hasFreeCriticalOrbit
  rw [hz] at hO ⊢
  exact boxPairBackground_of_rows_eq H.isFreeDataRegion H.exists_isFreeDataFamily hB' hO
    (boxPairRows_vary hB₂)

/-- **The configuration `U^r_0[·]` about a centre at a real field near it** (Core,
`def:box-pair`(ii), `prop:wilson-local-complex`, Step B, (B0)): at `V' = e^{iB'}V` it is on the
bonds of `X` the configuration `U^r_0` of the box at `V'`, with no gauge transformation. -/
theorem boxPairConfig_eq_of_vary (H : P.IsBoxPairCentre 𝔱 n hn Z Λ s h z B₃)
    (H' : P.IsBoxPairCentre 𝔱 n hn Z Λ s h z' B₃)
    (h𝔱 : 𝔱 = TransportRule.mean C.toScales P.hr P.hG)
    (hZ : (P.freeSeq n hn Z).MinimiserUniquenessHyp P.hr Z P.hG P.a₀v P.a₁v B₃')
    (hcol : (P.freeSeq n hn Z).HasCollar Z) {B' : C.outerBonds n hn Z Λ → G.lie}
    (hB' : ∀ c, ‖(B' c : Matrix (Fin N) (Fin N) ℂ)‖ ≤ z.outerRadius)
    (hB₂ : ∀ c, ‖(B' c : Matrix (Fin N) (Fin N) ℂ)‖ < Real.log 2)
    (hz : z'.outer = GField.vary _ B' 1 z.outer) {η : ℝ} (hη₀ : 0 ≤ η) (hη : η < 1 / 2)
    (hηr : η ≤ z.radius)
    (hW : G.IsMoveOn (C.bondsWithin n hn Z) (P.boxBackground 𝔱 n hn Z Λ s h z.outer).toConfig η
      (P.boxPairBackground 𝔱 n hn Z Λ s h z z'.outer.toConfig))
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn Z) :
    P.boxPairConfig 𝔱 n hn Z Λ s h z z'.outer.toConfig b.1 b.2 = z'.field.toConfig b.1 b.2 := by
  have hbg := H.boxPairBackground_eq_of_vary H' hB' hB₂ hz
  have hZn : (C.cells n hn).IsUnion Z :=
    H.isFreeDataRegion.isUnion.of_dvd (C.cells_side_dvd_r hn)
  obtain ⟨V₀, hV₀⟩ : ∃ V₀, V₀ = cubeData C P.hr n hn (P.boxBackground 𝔱 n hn Z Λ s h z.outer) :=
    ⟨_, rfl⟩
  obtain ⟨V₁, hV₁⟩ : ∃ V₁, V₁ = cubeData C P.hr n hn (P.boxBackground 𝔱 n hn Z Λ s h z'.outer) :=
    ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = Data.piecewise (fun i hi ↦ C.bondsWithin i hi Z) V₁ V₀ := ⟨_, rfl⟩
  have hVV₁ : V.EqOnBondsUpTo n Z V₁ := Data.eqOnBondsUpTo_iff.2 fun i hi _ c hc ↦ by
    rw [hV]
    exact Data.piecewise_apply_of_mem hi (μ := c.1) (y := c.2)
      (Scales.mem_bondsWithin.2 ⟨CubeGrid.mem_pointsIn.1 (mem_bondsIn.1 hc).1,
        CubeGrid.mem_pointsIn.1 (mem_bondsIn.1 hc).2⟩)
  have hdata : (ComplexData.piecewise (fun i hi ↦ C.bondsWithin i hi Z)
      (C.complexStraightData n hn (P.boxPairBackground 𝔱 n hn Z Λ s h z z'.outer.toConfig))
        V₀.toComplex).toLayer (P.freeSeq n hn Z) = V.toLayer (P.freeSeq n hn Z) := by
    rw [← ComplexData.toLayer_toComplex, ComplexData.toLayer_eq_toLayer_iff, hbg]
    intro j hj c hc
    have hjn : j ≤ n := le_of_mem_layerBonds_freeSeq hc
    rw [hV, Data.toComplex_piecewise]
    by_cases hcZ : c ∈ C.bondsWithin j hj Z
    · rw [ComplexData.piecewise_apply_of_mem hj hcZ, ComplexData.piecewise_apply_of_mem hj hcZ,
        hV₁, toComplex_cubeData_apply P.hr C hn _ hjn]
    · rw [ComplexData.piecewise_apply_of_notMem hj hcZ,
        ComplexData.piecewise_apply_of_notMem hj hcZ]
  have hrows := layerRows_boxPairData_mem_rowPolydiscC (P := P) (𝔱 := 𝔱) hZn hη₀
    (by linarith [Real.log_two_gt_d9]) hW
  have hmove := isMoveOn_boxPairData (P := P) (𝔱 := 𝔱) hZn hη₀ hW
  rw [← hV₀] at hrows hmove
  rw [hdata, DomainSeq.layerRows_toLayer] at hrows
  have hlt : ∀ c, ‖((V.toLayer (P.freeSeq n hn Z) c * (V₀.toLayer (P.freeSeq n hn Z) c)⁻¹ :
      (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 := fun c ↦ by
    rw [← hdata]
    refine ((hmove _ c.2.1).norm_mul_inv_sub_one_le (by linarith)
      ((P.freeSeq n hn Z).mem_layerBonds_lbondSite c)).trans_lt (by linarith)
  have hdef := H.isFreeDefined
  have hdef' := H'.isFreeDefined
  rw [boxPairConfig, ← hV₀, hdata, DomainSeq.complexAxialMinimiser_toLayer hZ hcol
    (hV₀ ▸ H.isBase) (hV₀ ▸ hdef.1)
    (by rw [H.restrict_field, boxMinimiser, freeMinimiser, ← hV₀, h𝔱])
    ((hVV₁.isRegularData_iff hn hZn (P.freeSeq_Ω_succ n hn Z)).2 (hV₁ ▸ hdef'.1))
    (DomainSeq.dataRows_mem_rowPolydisc_of_mem_rowPolydiscC hlt
      ⟨hrows.1, hrows.2.trans hηr⟩) hlt hb]
  rw [hVV₁.axialMinimiser_eq hn hZn hcol.Ω_one_subset (P.freeSeq_Ω_succ n hn Z)]
  have := congrFun H'.restrict_field ⟨b, hb⟩
  rw [boxMinimiser, freeMinimiser, ← hV₁, h𝔱] at this
  rw [← this]
  rfl

end IsBoxPairCentre

end CubeTestParams

end CoreLean.WilsonLoop
