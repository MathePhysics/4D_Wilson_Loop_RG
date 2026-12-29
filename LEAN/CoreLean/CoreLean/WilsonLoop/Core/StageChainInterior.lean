module

public import CoreLean.WilsonLoop.Core.StageChainEnds
public import CoreLean.WilsonLoop.Core.StageChainOpenPos
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.MeasurableSpace.PiFinsetContinuous

/-!
# Interior points of the domain of the chain of the stages

The domain of the composite of the stages of the operation `𝐑` on a small and old component `X`
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:stage-coordinates`;
`Label.IsSmallOld.stageChainDomain`) is cut out, stage by stage, by the conditions of the domains
of the coordinates of the stages: `W ∈ 𝒲 = {φ_m ≠ 0}` and `g_j ‖B‖_∞ ≤ a_8`
(`stageCoordinateDomain`).  These conditions are a strict cut-off (`χ^{(m+1)}_X ≠ 0`) and two
non-strict bounds (the regularity of the data with `2 a_⋆`, the ball of the coordinates).  At a
point at which every stage holds *with room* (`Label.IsSmallOld.StageRoom`: the data regular with
a constant below `2 a_⋆`, `χ^{(m+1)}_X ≠ 0`, `g_j ‖B‖_∞ < a_8`), the domain of each stage is a
neighbourhood, and the map of each stage is continuous; so the point is an interior point of the
domain of the chain (`MinimiserConstants.IsStageNumbers.mem_interior_stageChainDomain`), by the
general statement on chains of maps (`Function.mem_interior_chainDomain`).

The two analytic inputs are stated at the level of one stage, in its natural variables (the data
`V`, the averages `W` and the coordinates `B`):

* `MinimiserConstants.IsStageNumbers.eventually_mem_stageCoordinateDomain`: near a point with room
  the variables stay in the domain of the coordinates of the stage;
* `MinimiserConstants.IsStageNumbers.continuousAt_stageMap`: the map `(V, W, B) ↦ Ψ(W, g_j B)` of
  the stage is continuous at a point with room.

Both are open (`sorry`): they rest on the continuity of the minimiser in the data
(`thm:background-field`(iii), proved as
`MinimiserConstants.IsMinimalOrbit.exists_continuousOn_axialMinimiser`), of the averages near
regular fields, and of the coordinates `Ψ` of `thm:fluctuation-coordinates` in the reference field
and the coordinates.  The reduction of the chain to them is proved.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.StageRoom`: a stage holds with room at its variables.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageStepPoint`: the data and the variables of a stage at
  a point of the chain.
* `CoreLean.WilsonLoop.Label.IsSmallOld.IsStageChainRoom`: every stage holds with room along the
  chain.

## Main statements

* `CoreLean.WilsonLoop.Data.continuous_overwrite`: overwriting data by variables is continuous.
* `CoreLean.WilsonLoop.Label.IsSmallOld.continuousAt_stageStep`,
  `CoreLean.WilsonLoop.Label.IsSmallOld.stageStepSet_mem_nhds`: a step of the chain is continuous,
  and its domain a neighbourhood, where the stage's map is continuous and its domain a
  neighbourhood.
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageNumbers.mem_interior_stageChainDomain`: a point at
  which every stage holds with room is an interior point of the domain of the chain.
* `CoreLean.WilsonLoop.Label.IsSmallOld.continuous_stageSlabEquiv_symm`: the variables of the top
  level are continuous in the field on the slab and the others.

## References

* Core, `lem:stage-coordinates`, `def:preparatory-tests`, `thm:fluctuation-coordinates`,
  `thm:background-field`(iii), `thm:minimiser`.
-/

@[expose] public section

open Finset Function Filter Topology MeasureTheory

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup

variable {N : ℕ}

/-! ### Overwriting data is continuous -/

namespace Data

variable {G : GaugeGroup N} {hG : G.LieInput} {S : Scales}

/-- **Data overwritten by variables are continuous in the data and the variables jointly.** -/
theorem continuous_overwrite_uncurry (A : Finset (S.Bond ⊕ S.Bond)) :
    Continuous (uncurry fun V₀ : Data G S ↦ V₀.overwrite (hG := hG) A) := by
  refine continuous_pi fun i ↦ continuous_pi fun μ ↦ continuous_pi fun y ↦ ?_
  by_cases h : .inl ⟨i, μ, y⟩ ∈ A
  · rw [show (fun q ↦ uncurry (fun V₀ : Data G S ↦ V₀.overwrite (hG := hG) A) q i μ y) =
        fun q ↦ (q.2 ⟨_, h⟩ : G.carrier) from funext fun q ↦ q.1.toBond_overwrite_of_mem q.2 h]
    exact (continuous_apply _).comp continuous_snd
  · rw [show (fun q ↦ uncurry (fun V₀ : Data G S ↦ V₀.overwrite (hG := hG) A) q i μ y) =
        fun q ↦ q.1 i μ y from funext fun q ↦ q.1.toBond_overwrite_of_notMem q.2 h]
    exact (continuous_apply y).comp ((continuous_apply μ).comp
      ((continuous_apply i).comp continuous_fst))

/-- **Data overwritten by variables are continuous in the variables.** -/
theorem continuous_overwrite (V₀ : Data G S) (A : Finset (S.Bond ⊕ S.Bond)) :
    Continuous (V₀.overwrite (hG := hG) A) :=
  (continuous_overwrite_uncurry A).comp (Continuous.prodMk_right V₀)

end Data

namespace Label

namespace IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {G : GaugeGroup N} [CompactSpace G.carrier] {P : ROperationParams}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {m : ℕ}
  (hm : P.oldOrder n + m < n)

/-! ### The reindexings of the variables of a stage are continuous -/

omit [CompactSpace G.carrier] in
/-- The reindexing of the variables which a stage takes, as averages and coordinates, is
continuous. -/
theorem continuous_stageInEquiv : Continuous (stageInEquiv (ℓ := ℓ) (X := X) 𝔫 hm) := by
  unfold stageInEquiv
  open MeasurableEquiv in
  exact continuous_trans (continuous_piFinsetDisjSum _ _ _)
    (continuous_prodCongr (continuous_piFinsetMap _ _ _)
      (continuous_trans (continuous_piFinsetMap _ _ _)
        (continuous_trans (continuous_piFinsetMap_symm _ _ _) (continuous_finsetPiCongr _))))

omit [CompactSpace G.carrier] in
/-- The reindexing of the field which a stage gives, back to the variables of the chain, is
continuous. -/
theorem continuous_stageOutEquiv_symm : Continuous (hX.stageOutEquiv 𝔫 hm).symm := by
  unfold stageOutEquiv
  open MeasurableEquiv in
  exact continuous_trans_symm (continuous_piFinsetMap_symm _ _ _)
    (continuous_trans_symm (continuous_piFinsetMap_symm _ _ _)
      (continuous_trans_symm (by exact continuous_piFinsetMap (fun _ ↦ G.carrier) _ _)
        (continuous_finsetPiCongr_symm _)))

/-! ### A stage with room -/

/-- **The stage `j = h + m` holds with room** at the data `V` and the averages and coordinates
`p = (W, B)` (Core, `lem:stage-coordinates`, `def:preparatory-tests`): the data `V^{(m+1)}` (`V`
with `W` on `𝖼(D_j)`) are regular on `X` with a constant smaller than `2 a_⋆` and than `a^v_1`,
the cascade `χ^{(m+1)}_X` does not vanish at them, and `g_j ‖B‖_∞ < a_8`.  The first and the last
condition are the strict forms of the conditions of the domain of the coordinates of the stage
(`stageCoordinateDomain`), into which a stage with room falls
(`StageRoom.mem_stageCoordinateDomain`).  The bound by `a^v_1`, the constant of the regularity of
the data of the minimisers (`IsStageRegular`), is implied by the first in the Core, which assumes
`2 a_⋆ ≤ a^v_1` (`prop:preparatory-tests`); it keeps the minimiser `U^{(m+1)}_{n,X}` defined near
the point, where it is continuous in the data. -/
structure StageRoom (V : Data G C.toScales)
    (p : ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse →
        G.carrier) ×
      ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds →
        LieSpace 𝔫.cubeTest.hG)) : Prop where
  /-- The data `V^{(m+1)}` are regular with a constant smaller than `2 a_⋆` and than `a^v_1`. -/
  regular : ∃ ε < 2 * P.aStar, ε < 𝔫.cubeTest.a₁v ∧ p.1 ∈ hX.stageRegularSet hL 𝔫 m hm V ε
  /-- `χ^{(m+1)}_X ≠ 0`. -/
  cascadeFunction_ne_zero : hX.cascadeFunction hL 𝔫 (m + 1)
    (ℓ.stageNewData P.toOperationParams X (P.oldOrder n + m) hm V p.1) ≠ 0
  /-- `g_j ‖B‖_∞ < a_8`. -/
  norm_lt : ‖lieForm 𝔫.cubeTest.hG _ (𝔫.g (P.oldOrder n + m) • p.2)‖ <
    fluctCoordRadius 𝔫.cubeTest.r C.L

variable {hX hL 𝔫 hm} in
/-- **A stage with room falls in the domain of its coordinates**: `W ∈ 𝒲` and `g_j ‖B‖_∞ ≤ a_8`. -/
theorem StageRoom.mem_stageCoordinateDomain {V : Data G C.toScales}
    {p : ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse →
        G.carrier) ×
      ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds →
        LieSpace 𝔫.cubeTest.hG)}
    (h : hX.StageRoom hL 𝔫 hm V p) : p ∈ hX.stageCoordinateDomain hL 𝔫 m hm V := by
  obtain ⟨ε, hε, -, hp⟩ := h.regular
  exact ⟨⟨h.cascadeFunction_ne_zero, IsRegularData.mono hp hε.le⟩, h.norm_lt.le⟩

/-! ### The steps of the chain near a stage with room -/

variable (V₀ : Data G C.toScales)

/-- **The data and the variables of the stage `h + m`** at the variables `q` of the stage, those
which it keeps and those which it takes: the data `V₀` overwritten by the kept variables, and the
taken variables as averages `W` and coordinates `B`. -/
def stageStepPair
    (q : ℓ.stageStepSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m) hm) :
    Data G C.toScales ×
      (((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse →
          G.carrier) ×
        ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds →
          LieSpace 𝔫.cubeTest.hG)) :=
  (V₀.overwrite _ q.1, stageInEquiv 𝔫 hm q.2)

omit [CompactSpace G.carrier] in
/-- The data and the variables of a stage are continuous in the variables of the stage. -/
theorem continuous_stageStepPair : Continuous (stageStepPair (ℓ := ℓ) (X := X) 𝔫 hm V₀) :=
  ((V₀.continuous_overwrite _).comp continuous_fst).prodMk
    ((continuous_stageInEquiv 𝔫 hm).comp continuous_snd)

/-- **The data and the variables of the stage `h + m` at a point of the chain** of the level
`h + m + 1` (`stageStepPair` at the splitting of the point into the variables which the stage
keeps and those which it takes). -/
def stageStepPoint
    (x : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + (m + 1))) :
    Data G C.toScales ×
      (((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse →
          G.carrier) ×
        ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds →
          LieSpace 𝔫.cubeTest.hG)) :=
  stageStepPair 𝔫 hm V₀ (Equiv.piFinsetUnionSplit (ℓ.stageChainIndex_succ_eq
    (Nat.le_add_right _ _) hm) (ℓ.disjoint_stageKeptIndex_stageInIndex hm) x)

omit [CompactSpace G.carrier] in
/-- The data and the variables of a stage at a point of the chain are continuous in the point. -/
theorem continuous_stageStepPoint : Continuous (stageStepPoint (ℓ := ℓ) (X := X) 𝔫 hm V₀) :=
  (continuous_stageStepPair 𝔫 hm V₀).comp (MeasurableEquiv.continuous_piFinsetUnionSplit
    (ℓ.stageChainIndex_succ_eq (Nat.le_add_right _ _) hm)
    (ℓ.disjoint_stageKeptIndex_stageInIndex hm))

variable {hX hL 𝔫 hm V₀}

/-- **The domain of a step of the chain is a neighbourhood of a point** at whose data and
variables the domain of the coordinates of the stage is a neighbourhood. -/
theorem stageStepSet_mem_nhds
    {x : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + (m + 1))}
    (h : ∀ᶠ q in 𝓝 (stageStepPoint 𝔫 hm V₀ x), q.2 ∈ hX.stageCoordinateDomain hL 𝔫 m hm q.1) :
    hX.stageStepSet hL 𝔫 V₀ m ∈ 𝓝 x := by
  rw [stageStepSet_of_lt hX hL 𝔫 V₀ hm]
  exact (continuous_stageStepPoint 𝔫 hm V₀).continuousAt.preimage_mem_nhds h

open Classical in
/-- **A step of the chain is continuous at a point** at whose data and variables the domain of the
coordinates of the stage is a neighbourhood and its map `Ψ(W, g_j B)` is continuous: there the
step is the map of the stage (`Set.piecewise`), through continuous reindexings. -/
theorem continuousAt_stageStep
    {x : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + (m + 1))}
    (h : ∀ᶠ q in 𝓝 (stageStepPoint 𝔫 hm V₀ x), q.2 ∈ hX.stageCoordinateDomain hL 𝔫 m hm q.1)
    (hc : ContinuousAt (fun q ↦ hX.stageMap hL 𝔫 m hm q.1 q.2) (stageStepPoint 𝔫 hm V₀ x)) :
    ContinuousAt (hX.stageStep hL 𝔫 V₀ m) x := by
  rw [stageStep_of_lt hX hL 𝔫 V₀ hm]
  refine continuousAt_piFinsetUnionSkew ?_
  have hpt := (continuous_stageStepPair (ℓ := ℓ) (X := X) 𝔫 hm V₀).continuousAt
    (x := Equiv.piFinsetUnionSplit (ℓ.stageChainIndex_succ_eq (Nat.le_add_right _ _) hm)
      (ℓ.disjoint_stageKeptIndex_stageInIndex hm) x)
  have hD := hpt.preimage_mem_nhds h
  have hc' : ContinuousAt (fun q ↦ hX.stageMap hL 𝔫 m hm q.1 q.2) (stageStepPair 𝔫 hm V₀
    (Equiv.piFinsetUnionSplit (ℓ.stageChainIndex_succ_eq (Nat.le_add_right _ _) hm)
      (ℓ.disjoint_stageKeptIndex_stageInIndex hm) x)) := hc
  have hF := (continuous_stageOutEquiv_symm hX 𝔫 hm).continuousAt.comp (hc'.comp hpt)
  rw [stageStepMap, uncurry_curry]
  exact hF.congr (eventuallyEq_of_mem hD (Set.piecewise_eqOn _ _ _)).symm

/-! ### The chain with room -/

variable (hX hL 𝔫 V₀)

/-- **Every stage holds with room along the chain** at a point `x` of the level `h + (n - h)`:
at each stage `h + m < n`, at the data and the variables of the stage at the image of `x` in the
level `h + m + 1` (`stageStepPoint`). -/
def IsStageChainRoom
    (x : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG
      (P.oldOrder n + (n - P.oldOrder n))) : Prop :=
  ∀ m (hm : P.oldOrder n + m < n),
    hX.StageRoom hL 𝔫 hm (stageStepPoint 𝔫 hm V₀ (hX.stageChain hL 𝔫 V₀ (m + 1) x)).1
      (stageStepPoint 𝔫 hm V₀ (hX.stageChain hL 𝔫 V₀ (m + 1) x)).2

end IsSmallOld

end Label

/-! ### The splitting of the top level at the slab -/

namespace Label

/-- **The variables of the level `n` are continuous in the field on the slab and the others**: the
splitting `stageSlabEquiv` is a reindexing of finitely many variables. -/
theorem IsSmallOld.continuous_stageSlabEquiv_symm {C : CubeSystem} {j : ℕ} {ℓ : Label C (j + 1)}
    {P : ROperationParams} {X : Finset (C.pi (j + 1) ℓ.ord_le).Idx} {G : GaugeGroup N}
    (hG : G.LieInput) (hX : ℓ.IsSmallOld P.toOperationParams X) (hℓ : ℓ.IsolatedRelics) :
    Continuous (hX.stageSlabEquiv hG hℓ).symm := by
  unfold stageSlabEquiv
  open MeasurableEquiv in
  exact continuous_trans_symm (continuous_piFinsetUnionSplit_symm _ _)
    (continuous_prodCongr_symm (continuous_trans_symm (continuous_piFinsetMap_symm _ _ _)
      (continuous_piFinsetMap_symm _ _ _)) continuous_id)

end Label

/-! ### The analytic inputs and the interior points -/

namespace MinimiserConstants

open Label Label.IsSmallOld

variable {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] [NeZero N] {r : ℝ}
  {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ} {eMc : ℕ}
  {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {m : ℕ}

/-- **Near a stage with room the variables stay in the domain of the coordinates of the stage**
(Core, `lem:stage-coordinates`, `def:preparatory-tests`; the openness of `𝒲 = {φ_m ≠ 0}` where
`φ_m` holds with room): if the stage `j = h + m` holds with room at the data `V` and the variables
`p = (W, B)`, then at all data and variables near `(V, p)`, `W ∈ 𝒲` and `g_j ‖B‖_∞ ≤ a_8`.

The thresholds `ε_i`, `i ≤ n`, do not vanish (`hε`; the Core has `ε_j > 0` throughout).  Without
this the statement is false: with `ε_i = 0` the cascade tests `f_□ = sup dev(U) / ε_i ∈ {0, ∞}`,
and `χ^{(m+1)}_X ≠ 0` becomes the closed condition that the minimiser is flat on the tested
plaquettes, which holds at trivial data but fails at data perturbed nearby.  `G` is connected
(Core, `G` compact connected; the continuity of the minimiser,
`IsMinimalOrbit.exists_continuousOn_axialMinimiser`, uses it).

The expected proof: the ball condition is open in its strict form; the regularity of the data
reads finitely many plaquettes of the data and of their averages, continuous in the data near
regular data, so that a constant below `2 a_⋆` stays below it nearby; and `χ^{(m+1)}_X` is a
product of soft cut-offs `χ̄_c` of the plaquettes of the minimiser `U^{(m+1)}_{n,X}`, which is
continuous in the data regular with `2 a_⋆ ≤ a^v_1` (`thm:background-field`(iii),
`MinimiserConstants.IsMinimalOrbit.exists_continuousOn_axialMinimiser`), and `χ̄_c ≠ 0` is an
open condition.  `sorry`, a debt. -/
theorem IsStageNumbers.eventually_mem_stageCoordinateDomain
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n)
    {V : Data G C.toScales}
    {p : ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse →
        G.carrier) ×
      ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds →
        LieSpace 𝔫.cubeTest.hG)}
    (hε : ∀ i ≤ n, 𝔫.ε i ≠ 0) (h : hX.StageRoom hL 𝔫 hm V p) :
    ∀ᶠ q in 𝓝 (V, p), q.2 ∈ hX.stageCoordinateDomain hL 𝔫 m hm q.1 := by
  sorry

/-- **The map of a stage is continuous at a stage with room** (Core, `lem:stage-coordinates`(i)
and its proof, `thm:fluctuation-coordinates`): `(V, W, B) ↦ Ψ(W, g_j B)`, the coordinates `Ψ`
about the reference field `V^ref_W`, is continuous at data and variables at which the stage holds
with room.  `G` is connected (Core, `G` compact connected), as the continuity of the minimiser
which the proof uses asks.

The expected proof: the reference field `V^ref_W = M^j(U^{(m+1)}_{n,X})` is continuous in the data
regular with `2 a_⋆` (the Core, proof of `lem:stage-coordinates`(i): the minimiser in the axial
gauge is holomorphic in the data near regular data, `thm:background-field`(iii);
`MinimiserConstants.IsMinimalOrbit.exists_continuousOn_axialMinimiser` and
`IsMinimalOrbit.continuousOn_restrict_evaluationField` give it in the data), and the coordinates
`Ψ(W, B̃) = e^{i B'_W(B̃)} V^ref_W` are continuous in the reference field and in `B̃`
(`thm:fluctuation-coordinates`: `C_W`, `h_W` and `D̃_W` are continuous in the reference field on
the settings of the coordinates).

What is still missing: `Core/StageChainContinuity.lean` derives this
(`IsStageNumbers.continuousAt_stageMap_of_le`) from
`IsStageNumbers.eventually_mem_stageCoordinateDomain` under two conditions which are not
hypotheses here: `2 a_⋆ ≤ a^v_1`, the domain of the minimiser on which its continuity is known
(`IsStageNumbers` gives `2 a_⋆ ≤ c` only), and `ε_i ≠ 0` for `i ≤ n`, which that input asks.
`sorry`, a debt. -/
theorem IsStageNumbers.continuousAt_stageMap
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n)
    {V : Data G C.toScales}
    {p : ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse →
        G.carrier) ×
      ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds →
        LieSpace 𝔫.cubeTest.hG)}
    (h : hX.StageRoom hL 𝔫 hm V p) :
    ContinuousAt (fun q ↦ hX.stageMap hL 𝔫 m hm q.1 q.2) (V, p) := by
  sorry

/-- **A point at which every stage holds with room is an interior point of the domain of the
chain of the stages** (Core, `lem:stage-coordinates`): at each stage the domain of the step is a
neighbourhood of the image of the point (`IsStageNumbers.eventually_mem_stageCoordinateDomain`)
and the step is continuous there (`IsStageNumbers.continuousAt_stageMap`), so that the point is
an interior point of the domain of the chain (`Function.mem_interior_chainDomain`).  The
thresholds `ε_i`, `i ≤ n`, do not vanish (`hε`), as the first input asks. -/
theorem IsStageNumbers.mem_interior_stageChainDomain
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (V₀ : Data G C.toScales)
    {x : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG
      (P.oldOrder n + (n - P.oldOrder n))}
    (hε : ∀ i ≤ n, 𝔫.ε i ≠ 0) (h : hX.IsStageChainRoom hL 𝔫 V₀ x) :
    x ∈ interior (hX.stageChainDomain hL 𝔫 V₀) := by
  have hlt : ∀ k ∈ Finset.Ico 0 (n - P.oldOrder n), P.oldOrder n + k < n := fun k hk ↦ by
    have := (Finset.mem_Ico.1 hk).2; omega
  exact Function.mem_interior_chainDomain (X := fun m ↦ ℓ.stageChainSpace P.toOperationParams X
      𝔫.cubeTest.hG (P.oldOrder n + m)) (hX.stageChain_self hL 𝔫 V₀)
    (fun m hm ↦ hX.stageChain_of_lt hL 𝔫 V₀ hm)
    (fun k hk ↦ stageStepSet_mem_nhds
      (hN.eventually_mem_stageCoordinateDomain hc hX hL (hlt k hk) hε (h k (hlt k hk))))
    fun k hk ↦ continuousAt_stageStep
      (hN.eventually_mem_stageCoordinateDomain hc hX hL (hlt k hk) hε (h k (hlt k hk)))
      (hN.continuousAt_stageMap hc hX hL (hlt k hk) (h k (hlt k hk)))

end MinimiserConstants

end WilsonLoop

end CoreLean
