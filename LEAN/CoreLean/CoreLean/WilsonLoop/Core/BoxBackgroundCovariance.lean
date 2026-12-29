module

public import CoreLean.WilsonLoop.Core.BoxBackground
public import CoreLean.WilsonLoop.Core.FreeMinimiserRegular
public import CoreLean.WilsonLoop.Core.ShellForest
public import CoreLean.WilsonLoop.Core.TorusMinimiserCellGauge
public import CoreLean.WilsonLoop.Lattice.FieldVariationGauge
public import CoreLean.WilsonLoop.Lattice.SliceGauge

/-!
# The background of the box is gauge covariant

The problem of `prop:free-data` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) is covariant
under the gauge transformations `u` of `T^{(n)}`: `U_{n,Z}(V^u) = U_{n,Z}(V)^{ũ}`, `ũ` the
transformation with the value `u(y)` on the cell of `y`, so the least action is invariant and `u`
carries the critical small extensions of `V` to those of `V^u`.

The background `V^r_Λ` (`def:box-background`(iii)) is the critical small extension equal to `1` on
the gauge tree `G_r`, a condition which `u` does not preserve.  It is preserved by the correction
`u'` of `u` which is on the box the constant `u(o)`, `o` the outer end of the root bond of `G_r`
(`GaugeTransform.IsSliceCorrection`, `exists_isSliceCorrection_gaugeTree`).  The outer fields of
`V^u` and `V^{u'}` are the same, so `V^r_Λ(V^u) = V^r_Λ(V)^{u'}` wherever `V^r_Λ(V)` exists, and it
exists at `V^u` iff it does at `V`.

## Main statements

* `CoreLean.WilsonLoop.exists_isSliceCorrection_gaugeTree`: the correction for the gauge tree of a
  box shorter than the torus.
* `CoreLean.WilsonLoop.CubeTestParams.freeMinimiser_smul`, `CubeTestParams.freeAction_smul`: the
  minimiser with free data is covariant, its action is invariant.
* `CoreLean.WilsonLoop.CubeTestParams.smul_mem_freeCriticalSet_smul_iff`: the critical small
  extensions are carried to critical small extensions.
* `CoreLean.WilsonLoop.CubeTestParams.hasBoxBackground_smul_iff`,
  `CubeTestParams.boxBackground_smul`: the background of the box.
* `CoreLean.WilsonLoop.CubeTestParams.isBoxDefined_smul_iff`, `CubeTestParams.boxMinimiser_smul`:
  the configuration `U^r_0`.
* `CoreLean.WilsonLoop.CubeTestParams.boxTestFactor_smul`: the test `χ_{n,Λ}` is invariant.

## Implementation notes

* The hypotheses of `thm:minimiser` enter as `DomainSeq.MinimiserUniquenessHyp` for the minimal
  sequence of `Z`: without the uniqueness the junk-free choice of `U_{n,Z}` need not be covariant.
* Where `V^r_Λ` does not exist, the definition gives the junk value `V`, and
  `V^r_Λ(V^u) = V^u` is not the transform by `u'`; the functions of `V^r_Λ` are `0` there.

## References

* Core, `prop:free-data`(i), `def:box-background`, `lem:problem-covariance`, `thm:minimiser`(ii),
  `lem:axial-representative`, `def:box-fluctuation`(i).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The correction for the gauge tree of a box -/

/-- **A gauge transformation has a correction which preserves the slice of `G_r`** (Core,
`def:box-background`(ii), (iii)), for a box `Q` shorter than the torus: the transformation which is
on `Q` the constant `u(o)`, `o` the outer end of the root bond, and `u` elsewhere.  The bonds of the
tree have both ends in `Q`, and `G_r` has one more bond. -/
theorem exists_isSliceCorrection_gaugeTree {K : Type*} {m : ℕ} [NeZero m] (h : LatticeSymm m)
    {Q : Finset (Site m)} (hQ : Cubes.IsBox Q) (hshort : Cubes.InShortBox Q)
    (u : GaugeTransform K m) :
    ∃ (k : K) (u' : GaugeTransform K m), (∀ x ∈ Q, u' x = k) ∧
      GaugeTransform.IsSliceCorrection (Q : Set (Site m)) (gaugeTree h Q : Set (Fin 4 × Site m))
        u u' := by
  classical
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · refine ⟨u 0, u, by simp, fun _ _ ↦ rfl, fun b hb ↦ ?_⟩
    simp [mem_gaugeTree, mem_axialTree, mem_axialRoot] at hb
  obtain ⟨b₀, hb₀, x, hx, o, ho, hends⟩ := exists_pullbackBonds_axialRoot_eq h hQ hshort hne
  refine ⟨u o, .ofFun fun z ↦ if z ∈ Q then u o else u z, fun z hz ↦ ite_eq_left hz,
    fun z hz ↦ ite_eq_right hz, fun b hb ↦ ?_⟩
  have key : ∀ z ∈ bondEnds b, (if z ∈ Q then u o else u z) = u o := fun z hz ↦ by
    split_ifs with hzQ
    · rfl
    · rcases mem_union.1 (mem_gaugeTree.1 hb) with ht | ht
      · have h1 := mem_bondsIn.1 (axialTree_subset_bondsIn _ ht)
        have h2 : h.site z ∈ bondEnds (h.imageBond b) := by
          rw [h.bondEnds_imageBond]
          exact Sym2.mem_map.2 ⟨z, hz, rfl⟩
        refine absurd (h.site_mem_image_site.1 ?_) hzQ
        rcases Sym2.mem_iff.1 h2 with e | e
        exacts [e ▸ h1.1, e ▸ h1.2]
      · have hbb : b = b₀ := mem_singleton.1 (hb₀ ▸ (LatticeSymm.mem_pullbackBonds h).2 ht)
        rw [hbb, hends, Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        exacts [absurd hx hzQ, rfl]
  exact (key _ (Sym2.mem_mk_left _ _)).trans (key _ (Sym2.mem_mk_right _ _)).symm

/-! ### The small extensions -/

namespace Scales

variable {S : Scales} {n : ℕ} {hn : n ≤ S.k}

/-- The bonds with an end in `Λ` contain the bonds at the points of `T^{(n)}` in `Λ`. -/
theorem containsBondsAt_bondsMeeting (Λ : Finset (Site S.size)) :
    GField.ContainsBondsAt (S.bondsMeeting n hn Λ)
      (↑((S.cells n hn).pointsIn Λ) : Set (S.cells n hn).Idx) :=
  fun _ hb ↦ notMem_pointsIn_of_notMem_bondsMeeting hb

/-- **A gauge transformation carries the small extensions of `V` to those of `V^u`.** -/
theorem smul_mem_smallExtensions_smul_iff {Z Λ : Finset (Site S.size)} {s : ℝ}
    (u : GaugeTransform G.carrier (S.cellNum n)) {V W : GField G (S.cellNum n)} :
    u • W ∈ S.smallExtensions n hn Z Λ s (u • V) ↔ W ∈ S.smallExtensions n hn Z Λ s V :=
  and_congr (GField.smul_mem_extensions_smul_iff u) (plaqSmallOn_smul_iff u)

end Scales

namespace CubeTestParams

variable [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {P : CubeTestParams C G}
  {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)} {s : ℝ}
  {B₃ : ℝ} (H : (P.freeSeq n hn Z).MinimiserUniquenessHyp P.hr Z P.hG P.a₀v P.a₁v B₃)
include H

/-! ### The minimiser with free data -/

/-- **The minimiser with free data is covariant** (Core, `lem:problem-covariance`,
`thm:minimiser`(ii), `lem:axial-representative`): `U_{n,Z}(V^u) = U_{n,Z}(V)^{ũ}` where it is
defined, `ũ` the transformation with the value `u(y)` on the cell of `y`, which preserves the axial
gauge of the minimal sequence of the order `n` (`DomainSeq.IsAxialGauge.gauge_cubeOf`). -/
theorem freeMinimiser_smul (u : GaugeTransform G.carrier (C.cellNum n))
    {V : GField G (C.cellNum n)} (hV : P.IsFreeDefined 𝔱 n hn Z V) :
    P.freeMinimiser 𝔱 n hn Z (u • V) =
      (P.freeMinimiser 𝔱 n hn Z V).gauge ((C.cells n hn).blockConst u) := by
  have e : cubeData C P.hr n hn (u • V) = _ := cubeData_gauge _ _ _ _ V u
  rw [freeMinimiser, freeMinimiser, e]
  exact H.axialMinimiser_gauge ((isFreeDefined_iff_isRegularData H).1 hV) _ fun F hF ↦
    hF.gauge_cubeOf hn (P.freeSeq_Ω_succ n hn Z) u

/-- **The least action is gauge invariant** (Core, `lem:problem-covariance`). -/
theorem freeAction_smul (u : GaugeTransform G.carrier (C.cellNum n)) (V : GField G (C.cellNum n)) :
    P.freeAction 𝔱 n hn Z (u • V) = P.freeAction 𝔱 n hn Z V := by
  unfold freeAction
  by_cases hV : P.IsFreeDefined 𝔱 n hn Z V
  · rw [freeMinimiser_smul H u hV, SupportField.action_gauge]
  · rw [freeMinimiser_of_not_isFreeDefined hV,
      freeMinimiser_of_not_isFreeDefined ((isFreeDefined_smul_iff H u).not.2 hV)]

/-- **A gauge transformation carries the critical small extensions of `V` to those of `V^u`**
(Core, `prop:free-data`(i)). -/
theorem smul_mem_freeCriticalSet_smul_iff (u : GaugeTransform G.carrier (C.cellNum n))
    {V W : GField G (C.cellNum n)} :
    u • W ∈ P.freeCriticalSet 𝔱 n hn Z Λ s (u • V) ↔ W ∈ P.freeCriticalSet 𝔱 n hn Z Λ s V :=
  and_congr (Scales.smul_mem_smallExtensions_smul_iff u)
    (GField.isCriticalOn_smul_iff (freeAction_smul H u))

/-! ### The background of the box -/

variable {h : LatticeSymm (C.cellNum n)} {u u' : GaugeTransform G.carrier (C.cellNum n)}
  (hu : GaugeTransform.IsSliceCorrection
    (↑((C.cells n hn).pointsIn Λ) : Set (C.cells n hn).Idx)
    (gaugeTree h ((C.cells n hn).pointsIn Λ) : Set (Fin 4 × Site (C.cellNum n))) u u')
include hu

/-- **The correction of `u` carries the critical small extensions of `V` equal to `1` on `G_r` to
those of `V^u`** (Core, `def:box-background`(iii)). -/
theorem smul_mem_boxCriticalGraph_iff {V W : GField G (C.cellNum n)} :
    (u • V, u' • W) ∈ P.boxCriticalGraph 𝔱 n hn Z Λ s h ↔
      (V, W) ∈ P.boxCriticalGraph 𝔱 n hn Z Λ s h := by
  refine and_congr ?_ (forall₂_congr fun b hb ↦ hu.smul_apply_eq_one_iff W hb)
  rw [← freeCriticalSet_eq_of_mem_extensions (V := u • V) (W := u' • V)
    (GField.smul_mem_extensions_smul_of_eqOn (Scales.containsBondsAt_bondsMeeting Λ) hu.eq_off V)]
  exact smul_mem_freeCriticalSet_smul_iff H u'

/-- **The background of the box exists at `V^u` iff it exists at `V`** (Core,
`def:box-background`(iii)), for a transformation `u` with a correction. -/
theorem hasBoxBackground_smul_iff {V : GField G (C.cellNum n)} :
    P.HasBoxBackground 𝔱 n hn Z Λ s h (u • V) ↔ P.HasBoxBackground 𝔱 n hn Z Λ s h V :=
  Iff.symm <| Equiv.existsUnique_congr (MulAction.toPerm (β := GField G (C.cellNum n)) u')
    (p := fun W ↦ (V, W) ∈ P.boxCriticalGraph 𝔱 n hn Z Λ s h)
    (q := fun W ↦ (u • V, W) ∈ P.boxCriticalGraph 𝔱 n hn Z Λ s h)
    fun _ ↦ (smul_mem_boxCriticalGraph_iff H hu).symm

/-- **The background of the box is covariant** (Core, `def:box-background`(iii)):
`V^r_Λ(V^u) = V^r_Λ(V)^{u'}` where it exists, `u'` the correction of `u`. -/
theorem boxBackground_smul {V : GField G (C.cellNum n)}
    (hV : P.HasBoxBackground 𝔱 n hn Z Λ s h V) :
    P.boxBackground 𝔱 n hn Z Λ s h (u • V) = u' • P.boxBackground 𝔱 n hn Z Λ s h V :=
  boxBackground_eq_of_mem ((hasBoxBackground_smul_iff H hu).2 hV)
    ((smul_mem_boxCriticalGraph_iff H hu).2 (boxBackground_spec hV))

/-- **`U^r_0` is defined at `V^u` iff it is defined at `V`** (Core, `def:box-background`(iii)). -/
theorem isBoxDefined_smul_iff {V : GField G (C.cellNum n)} :
    P.IsBoxDefined 𝔱 n hn Z Λ s h (u • V) ↔ P.IsBoxDefined 𝔱 n hn Z Λ s h V := by
  unfold IsBoxDefined
  rw [hasBoxBackground_smul_iff H hu]
  exact and_congr_right fun hV ↦ by
    rw [boxBackground_smul H hu hV, isFreeDefined_smul_iff H]

/-- **The configuration `U^r_0` of the box is covariant** (Core, `def:box-background`(iii)) where it
is defined: it is transformed by the correction `u'`, constant on the cells of `T^{(n)}`. -/
theorem boxMinimiser_smul {V : GField G (C.cellNum n)} (hV : P.IsBoxDefined 𝔱 n hn Z Λ s h V) :
    P.boxMinimiser 𝔱 n hn Z Λ s h (u • V) =
      (P.boxMinimiser 𝔱 n hn Z Λ s h V).gauge ((C.cells n hn).blockConst u') := by
  rw [boxMinimiser, boxMinimiser, boxBackground_smul H hu hV.1, freeMinimiser_smul H u' hV.2]

/-! ### The test of the box -/

omit hu
variable {T : Finset (Site C.size)} (hT : T ⊆ Z) (u : GaugeTransform G.carrier (C.cellNum n))
  (V : GField G (C.cellNum n))
include hT

/-- **The test of the box is gauge invariant** (Core, `def:box-background`(i)): the extensions of
`V^u` are the transforms of those of `V`, and the plaquettes of `U_{n,Z}` in `Z` are invariant. -/
theorem boxTest_smul : P.boxTest 𝔱 n hn Z Λ T (u • V) = P.boxTest 𝔱 n hn Z Λ T V := by
  unfold boxTest
  refine ((MulAction.toPerm u).iInf_congr fun W ↦ ?_).symm
  refine iInf_congr_Prop (GField.smul_mem_extensions_smul_iff u) fun _ ↦ ?_
  by_cases hW : P.IsFreeDefined 𝔱 n hn Z W
  · have hW' := (isFreeDefined_smul_iff H u).2 hW
    simp only [MulAction.toPerm_apply, hW, hW', iInf_pos]
    rw [freeMinimiser_smul H u hW, C.plaqTestValue_gauge n hT]
  · have hW' := (isFreeDefined_smul_iff H u).not.2 hW
    simp only [MulAction.toPerm_apply, hW, hW', iInf_neg, not_false_eq_true]

/-- **The test function `χ_{n,Λ}` of the box is gauge invariant** (Core,
`def:box-background`(i)). -/
theorem boxTestFactor_smul (κ ε : ℝ) :
    P.boxTestFactor 𝔱 n hn Z Λ κ ε T (u • V) = P.boxTestFactor 𝔱 n hn Z Λ κ ε T V := by
  rw [boxTestFactor, boxTestFactor, boxTest_smul H hT]

end CubeTestParams

end WilsonLoop

end CoreLean

end
