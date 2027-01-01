module

public import CoreLean.WilsonLoop.Core.StageChainInterior
import CoreLean.WilsonLoop.Core.StageChainBounds

/-!
# Changing variables up to a marked stage

The volume estimate in Supplement `eq:excess-tests` uses the coordinates of the stages only up
to and including the stage with the displaced sharp test. Write `h` for the old order. After
`m` changes the integration variables are those of the level `h + m`. The map back to the old
fields reconstructs the stages in reverse order, starting with `h + m - 1`.

## Main statements

* `Label.IsSmallOld.stagePrefix_apply_inr` shows that reconstruction leaves the coordinates of
  earlier stages unchanged. Thus the coordinate read at each stage is the variable of the same
  bond at the terminal level.
* `MinimiserConstants.IsStageNumbers.mem_fieldOrCoordBall_of_mem_stagePrefix` bounds all these
  coordinates on the domain of the prefix.
* `MinimiserConstants.IsStageNumbers.isChangeOfVariables_stagePrefix` gives the change of
  variables with the product of the stage densities, together with the coordinate bounds.

## Implementation notes

Use `Function.chainComp` and `Function.chainDomain` with a free terminal index. At a mark of
offset `i` take `m = i + 1`. At the box take `m = n - h`, which recovers the map, domain and
weight of the full chain. The domain tests the charts, with their condition `W ∈ 𝒲`, only at
stages before the terminal level. The inclusion of the relevant support in its image is separate.

`stagePrefix_apply_inr`, `isChangeOfVariables_stagePrefix` and
`abs_g_mul_norm_val_le_of_mem_stagePrefix` generalise the full-chain lemmas
`stageChain_apply_inr`, `isChangeOfVariables_stageChain` and
`abs_g_mul_norm_val_le_of_mem_stageChainDomain` of the Core, respectively.

## References

* Supplement `eq:excess-tests`, `eq:stage-jac`, `prop:two-run-density-operation`,
  `prop:two-run-stopping`.
* Core `def:preparatory-tests`, `lem:stage-coordinates`, `eq:stage-jacobian`, `lem:r-decomposition`.
-/

public section

open Finset Function MeasureTheory MeasureTheory.Measure
open scoped ENNReal Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open GaugeGroup Label Label.IsSmallOld

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}

local notation "j₀" => (P.oldOrder n)
local notation "Lv" => (fun i : ℕ ↦ ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (j₀ + i))
local notation "πs" => (fun i : ℕ ↦ ℓ.stageChainMeasure P.toOperationParams X 𝔫.cubeTest.hG
  (j₀ + i))

namespace Label.IsSmallOld

variable (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  (V₀ : Data G C.toScales) {m : ℕ}

local notation "pathP" => (chainComp (X := Lv) (hX.stageStep hL 𝔫 V₀) m)
local notation "domP" => (chainDomain (X := Lv) (N := m) pathP (hX.stageStepSet hL 𝔫 V₀))

/-- In the prefix of Supplement `eq:excess-tests`, reconstructing stages from level `h + m`
back to `h + s` leaves every coordinate present at `h + s` unchanged, even off the domain. -/
theorem stagePrefix_apply_inr (hm : j₀ + m ≤ n) (x : Lv m) {s : ℕ} (hs : s ≤ m)
    {b : C.toScales.Bond}
    (hb : .inr b ∈ ℓ.stageChainIndex P.toOperationParams X (j₀ + s))
    (hb' : .inr b ∈ ℓ.stageChainIndex P.toOperationParams X (j₀ + m)) :
    pathP s x ⟨_, hb⟩ = x ⟨_, hb'⟩ := by
  induction hs using Nat.decreasingInduction with
  | self =>
    rw [chainComp_self]
    rfl
  | of_succ s hs ih =>
    have hj := (Nat.add_lt_add_left hs j₀).trans_le hm
    -- A stage produces fields only, so every coordinate on its output side is kept.
    have hkept := (mem_union.1 ((ℓ.stageChainIndex_eq hj).le hb)).resolve_right
      inr_notMem_stageOutIndex
    have hnext := (mem_sdiff.1 hkept).1
    rw [chainComp_of_lt _ hs, comp_apply, hX.stageStep_of_lt hL 𝔫 V₀ hj,
      piFinsetUnionSkew_apply_of_mem_left _ hkept hnext]
    exact ih hnext

/-- In the change of variables of Core `lem:stage-coordinates`(iii), the domain of one step
is the coordinate domain at the data overwritten by the kept variables. This reads the chart
condition of Supplement `eq:excess-tests` directly at the pair of averages and fluctuations. -/
theorem mem_stageStepSet_iff {k : ℕ} (hk : j₀ + k < n) {y : Lv (k + 1)} :
    y ∈ hX.stageStepSet hL 𝔫 V₀ k ↔
      (stageStepPoint 𝔫 hk V₀ y).2 ∈ hX.stageCoordinateDomain hL 𝔫 k hk
        (stageStepPoint 𝔫 hk V₀ y).1 := by
  rw [hX.stageStepSet_of_lt hL 𝔫 V₀ hk]
  rfl

/-- The fluctuation at a star bond read by stage `h + k` in the prefix of Supplement
`eq:excess-tests` is exactly its terminal variable, after reindexing to the unit lattice
(Core `def:preparatory-tests`(v), `lem:stage-coordinates`(i)). -/
theorem stageStepPoint_stagePrefix_apply (hm : j₀ + m ≤ n) (x : Lv m)
    {k : ℕ} (hk : k < m) (hk' : j₀ + k < n) {b : Fin 4 × Site (C.cellNum (j₀ + k))}
    (hb : b ∈ ℓ.stageStarBonds P.toOperationParams X (j₀ + k) hk')
    (hu : C.unitBond _ (hk'.trans_le ℓ.ord_le) b ∈
      (ℓ.stageCoordinateSets P.toOperationParams X (j₀ + k) hk').starBonds)
    (hi : .inr ⟨j₀ + k, b⟩ ∈ ℓ.stageChainIndex P.toOperationParams X (j₀ + m)) :
    (stageStepPoint 𝔫 hk' V₀ (pathP (k + 1) x)).2.2 ⟨_, hu⟩ =
      x ⟨.inr ⟨j₀ + k, b⟩, hi⟩ := by
  have hnext : .inr ⟨j₀ + k, b⟩ ∈ ℓ.stageChainIndex P.toOperationParams X (j₀ + (k + 1)) :=
    inr_mk_mem_stageChainIndex.2 (mem_stageChainStars.2
      ⟨⟨Nat.le_add_right _ _, Nat.lt_succ_self _, hk'⟩, hb⟩)
  rw [← hX.stagePrefix_apply_inr (𝔫 := 𝔫) hL V₀ hm x hk hnext hi]
  exact stageInEquiv_apply_snd 𝔫 hk' _ hb hu

/-- On the prefix domain in Supplement `eq:excess-tests`, the scaled norm at each star bond of
stage `h + k` is bounded by the radius of the chart (Core `eq:stage-jacobian`). This bound
does not require positivity of the coupling. -/
theorem abs_g_mul_norm_val_le_of_mem_stagePrefix (hm : j₀ + m ≤ n)
    {x : Lv m} (hx : x ∈ domP 0) {k : ℕ} (hk : k < m)
    {b : Fin 4 × Site (C.cellNum (j₀ + k))}
    (hb : b ∈ ℓ.stageStarBonds P.toOperationParams X (j₀ + k)
      ((Nat.add_lt_add_left hk j₀).trans_le hm))
    (hi : .inr ⟨j₀ + k, b⟩ ∈ ℓ.stageChainIndex P.toOperationParams X (j₀ + m)) :
    |𝔫.g (j₀ + k)| * ‖LieSpace.val (x ⟨.inr ⟨j₀ + k, b⟩, hi⟩ : LieSpace 𝔫.cubeTest.hG)‖ ≤
      fluctCoordRadius 𝔫.cubeTest.r C.L := by
  have hk' := (Nat.add_lt_add_left hk j₀).trans_le hm
  have hu : C.unitBond _ (hk'.trans_le ℓ.ord_le) b ∈
      (ℓ.stageCoordinateSets P.toOperationParams X (j₀ + k) hk').starBonds := by
    rw [starBonds_stageCoordinateSets]
    exact mem_map_of_mem _ hb
  have hstep := hx k (mem_Ico.2 ⟨Nat.zero_le _, hk⟩)
  have hdom := (hX.mem_stageStepSet_iff hL V₀ hk').1 hstep
  have h := (norm_val_le_norm_lieForm _ ⟨_, hu⟩).trans hdom.2
  rw [Pi.smul_apply, map_smul, norm_smul, Real.norm_eq_abs,
    hX.stageStepPoint_stagePrefix_apply hL V₀ hm x hk hk' hb hu hi] at h
  exact h

end Label.IsSmallOld

namespace MinimiserConstants.IsStageNumbers

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ} {eMc : ℕ}
  (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  (V₀ : Data G C.toScales) (m : ℕ)

local notation "pathP" => (chainComp (X := Lv) (hX.stageStep hL 𝔫 V₀) m)
local notation "domP" => (chainDomain (X := Lv) (N := m) pathP (hX.stageStepSet hL 𝔫 V₀))

include hN in
/-- In the volume estimate of Supplement `eq:excess-tests`, every field is unrestricted by
`fieldOrCoordBall` and each coordinate lies in the closed operator-norm ball of radius
`a₈ / |g_j|` on the domain of the prefix (Core `eq:stage-jacobian`). -/
theorem mem_fieldOrCoordBall_of_mem_stagePrefix (hm : j₀ + m ≤ n)
    {x : Lv m} (hx : x ∈ domP 0) :
    ∀ b, x b ∈ fieldOrCoordBall G 𝔫.cubeTest.hG
      (fun q : C.toScales.Bond ↦ fluctCoordRadius 𝔫.cubeTest.r C.L / |𝔫.g q.1|) b.1 := by
  rintro ⟨b | ⟨i, b⟩, hi⟩
  · exact Set.mem_univ _
  obtain ⟨⟨h₀, hlt, hin⟩, hb⟩ := mem_stageChainStars.1 (inr_mk_mem_stageChainIndex.1 hi)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h₀
  have hk := Nat.lt_of_add_lt_add_left hlt
  exact (le_div_iff₀' (abs_pos_of_pos (hN.g_pos hin))).2
    (hX.abs_g_mul_norm_val_le_of_mem_stagePrefix hL V₀ hm hx hk hb hi)

include hN hc in
/-- Core `eq:stage-jacobian` over the interval of offsets `[s, m)` in the proof of Supplement
`eq:excess-tests`. The product density carries the restricted measure at level `h + m` to the
measure at level `h + s` restricted to the image. -/
theorem isChangeOfVariables_stageSegment (hm : j₀ + m ≤ n) {s : ℕ} (hs : s ≤ m) :
    IsChangeOfVariables (pathP s)
      ((ℓ.stageChainMeasure P.toOperationParams X 𝔫.cubeTest.hG (j₀ + m)).restrict (domP s))
      (fun x ↦ ∏ k ∈ Ico s m, hX.stageStepWeight hL 𝔫 V₀ k (pathP (k + 1) x))
      ((ℓ.stageChainMeasure P.toOperationParams X 𝔫.cubeTest.hG (j₀ + s)).restrict
        (pathP s '' domP s)) := by
  have hj : ∀ {k}, k < m → j₀ + k < n :=
    fun hk ↦ (Nat.add_lt_add_left hk _).trans_le hm
  exact isChangeOfVariables_chain_of_standardBorel
    (X := Lv) (π := πs) (Φ := pathP) (f := hX.stageStep hL 𝔫 V₀)
    (chainComp_self _ _) (fun _ hk ↦ chainComp_of_lt _ hk)
    (fun _ hk ↦ hN.measurable_stageStep hc hX hL (hj hk) V₀)
    (fun _ hk ↦ hN.measurable_stageStepWeight hc hX hL (hj hk) V₀)
    (fun _ hk ↦ hX.measurableSet_stageStepSet hL 𝔫 (hj hk) V₀)
    (fun _ hk ↦ hN.isChangeOfVariables_stageStep hc hX hL (hj hk) V₀)
    (fun _ hk ↦ hN.injOn_stageStep hc hX hL (hj hk) V₀) hs

include hN hc in
/-- **Change of variables through any initial segment of stages** in the proof of Supplement
`eq:excess-tests`. The product of the first `m` stage densities (Core `eq:stage-jacobian`,
Supplement `eq:stage-jac`) gives the old field measure on the image, and the coordinates on the
domain satisfy the chart bounds. No test after the last of these stages is imposed. -/
theorem isChangeOfVariables_stagePrefix (hm : j₀ + m ≤ n) :
    IsChangeOfVariables (pathP 0)
      ((ℓ.stageChainMeasure P.toOperationParams X 𝔫.cubeTest.hG (j₀ + m)).restrict (domP 0))
      (fun x ↦ ∏ k ∈ range m, hX.stageStepWeight hL 𝔫 V₀ k (pathP (k + 1) x))
      ((ℓ.stageChainMeasure P.toOperationParams X 𝔫.cubeTest.hG (j₀ + 0)).restrict
        (pathP 0 '' domP 0)) ∧
    ∀ x ∈ domP 0, ∀ b, x b ∈ fieldOrCoordBall G 𝔫.cubeTest.hG
      (fun q : C.toScales.Bond ↦ fluctCoordRadius 𝔫.cubeTest.r C.L / |𝔫.g q.1|) b.1 := by
  rw [range_eq_Ico]
  exact ⟨hN.isChangeOfVariables_stageSegment hc hX hL V₀ m hm (Nat.zero_le _),
    fun _ hx ↦ hN.mem_fieldOrCoordBall_of_mem_stagePrefix hX hL V₀ m hm hx⟩

end MinimiserConstants.IsStageNumbers

end CoreLean.WilsonLoop
