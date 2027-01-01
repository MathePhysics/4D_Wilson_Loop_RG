module

public import CoreLean.WilsonLoop.Proof.StagePrefixShell
public import CoreLean.WilsonLoop.Proof.StagePrefixChange
import CoreLean.WilsonLoop.Proof.MarkedStageCoordinate

/-!
# The integral over the shell at a marked stage, in the old Haar variables

The volume estimate in the proof of Supplement `eq:excess-tests` bounds an integral over the old
fields, the variables of the level `h` of the chain of the stages (`h` the old order), of a function
which lives where the tests of the stages `h, …, i` have a nonzero soft part and the largest
logarithm of the marked stage `i = h + m` lies in a shell `[δ, δ + η]`. This file proves that
bound by changing the variables through the stages `h, …, i` only.

## Main statements

* `MinimiserConstants.IsStageNumbers.mem_image_stagePrefix`: where the soft tests of the first `m`
  stages do not vanish, the old fields are in the image of the domain of the prefix.
* `MinimiserConstants.IsStageNumbers.stagePrefix_mem_stageChainFieldSet`: along the prefix the
  variables have the fields of the successive data `V^{(k)}`.
* `MinimiserConstants.IsStageNumbers.lintegral_eq_lintegral_stagePrefix`: the integral of a
  function supported in the image, in the variables of the level `h + m`.
* `MinimiserConstants.IsStageNumbers.lintegral_stageLogPeak_old_le`: the integral over the shell.

## Implementation notes

The chain reads the fixed bonds from one datum `V₀`. A point of the support comes with a datum `V`
which has its fields and whose successive data agree with `V₀` on the bonds which the stages read.
This datum need not depend measurably on the point: the estimate at the terminal level asks no
measurability of it.

`mem_image_stagePrefix` and `stagePrefix_mem_stageChainFieldSet` generalise
`mem_image_stageChain` and `stageChain_mem_stageChainFieldSet` of the full chain to any number of
stages and to a datum `V₀` other than `V`.

## References

* Supplement `eq:excess-tests` and its proof, `eq:stage-jac`; used for
  `prop:two-run-density-operation`, `prop:two-run-stopping`.
* Core `def:successive-sequences`, `def:preparatory-tests`, `lem:stage-coordinates`,
  `eq:preparatory-field`, `eq:stage-jacobian`, `lem:r-decomposition`.
-/

public section

open Finset Function MeasureTheory MeasureTheory.Measure Module
open scoped ENNReal Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.MinimiserConstants.IsStageNumbers

open GaugeGroup LieSpace Label Label.IsSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ} {eMc : ℕ} {𝔫 : StageNumbers C G}
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  (V₀ : Data G C.toScales) (m : ℕ)

local notation "j₀" => (P.oldOrder n)
local notation "Lv" => (fun i : ℕ ↦ ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (j₀ + i))
local notation "πs" => (fun i : ℕ ↦ ℓ.stageChainMeasure P.toOperationParams X 𝔫.cubeTest.hG
  (j₀ + i))
local notation "Vk[" V "," k "]" => (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V k)
local notation "pathP" => (chainComp (X := Lv) (hX.stageStep hL 𝔫 V₀) m)
local notation "domP" => (chainDomain (X := Lv) (N := m) pathP (hX.stageStepSet hL 𝔫 V₀))

/-! ### The image of a prefix of the stages -/

include hN hc in
/-- **The old fields lie in the image of a prefix of the stages** where the soft tests of its
stages do not vanish (Core, `lem:stage-coordinates`(ii), `eq:preparatory-field`, chained as in the
proof of Supplement `eq:excess-tests`). The stages read the datum `V₀`, which agrees with the
successive data of `V` where they read it. Nothing is asked of the sharp tests or of the stages
after the prefix. -/
theorem mem_image_stagePrefix (hm : j₀ + m ≤ n) {V : Data G C.toScales} {z : Lv 0}
    (hz : z ∈ ℓ.stageChainFieldSet P.toOperationParams X 𝔫.cubeTest.hG (j₀ + 0) V)
    (hV : ∀ k < m, ∀ hk : j₀ + k < n,
      Set.EqOn V₀.toBond Vk[V,k].toBond (hX.stageDataReadBonds hL k hk) ∧
      hX.stageFactor hL 𝔫 k hk Vk[V,k] ≠ 0 ∧ hX.stageDeviationTest hL 𝔫 k hk Vk[V,k] ≠ 0) :
    z ∈ pathP 0 '' domP 0 := by
  refine subset_image_chainDomain (X := Lv) (Φ := pathP) (f := hX.stageStep hL 𝔫 V₀)
    (D := hX.stageStepSet hL 𝔫 V₀) (chainComp_self _ _) (fun _ hk ↦ chainComp_of_lt _ hk)
    (A := fun k ↦ ℓ.stageChainFieldSet P.toOperationParams X 𝔫.cubeTest.hG (j₀ + k) Vk[V,k])
    (fun k hkm y hy ↦ ?_) (Nat.zero_le _) hz
  have hk : j₀ + k < n := by omega
  obtain ⟨hread, hφ, hdev⟩ := hV k hkm hk
  rw [stageData_succ hk]
  exact hN.exists_stageStep_eq hc hX hL hk hread hφ hdev hy

include hN hc in
/-- **Along a prefix of the stages the variables have the fields of the successive data** (Core,
`lem:stage-coordinates`(i), (ii), `def:successive-sequences`(ii)): if the image at the level `h` of
a point of the domain has the fields of `V`, its image at the level `h + k` has those of
`V^{(k)}`. The stages read the datum `V₀`, which agrees with the successive data of `V` where they
read it. -/
theorem stagePrefix_mem_stageChainFieldSet (hm : j₀ + m ≤ n) {V : Data G C.toScales} {x : Lv m}
    (hx : x ∈ domP 0)
    (hz : pathP 0 x ∈ ℓ.stageChainFieldSet P.toOperationParams X 𝔫.cubeTest.hG (j₀ + 0) V)
    (hV : ∀ k < m, ∀ hk : j₀ + k < n,
      Set.EqOn V₀.toBond Vk[V,k].toBond (hX.stageDataReadBonds hL k hk))
    {k : ℕ} (hk : k ≤ m) :
    pathP k x ∈ ℓ.stageChainFieldSet P.toOperationParams X 𝔫.cubeTest.hG (j₀ + k) Vk[V,k] := by
  refine apply_mem_of_mem_chainDomain (X := Lv) (Φ := pathP) (f := hX.stageStep hL 𝔫 V₀)
    (D := hX.stageStepSet hL 𝔫 V₀) (fun _ hk ↦ chainComp_of_lt _ hk)
    (A := fun k ↦ ℓ.stageChainFieldSet P.toOperationParams X 𝔫.cubeTest.hG (j₀ + k) Vk[V,k])
    (fun k hkm w hw hz ↦ ?_) hx hz (Nat.zero_le k) hk
  have hk : j₀ + k < n := by omega
  rw [stageData_succ hk]
  exact hN.mem_stageChainFieldSet_of_stageStep_mem hc hX hL hk (hV k hkm hk) hw hz

/-! ### The integral in the variables of the marked stage -/

include hN hc in
/-- **The integral over the old fields in the variables of a prefix of the stages** (Core,
`eq:stage-jacobian`, as used in the proof of Supplement `eq:excess-tests`): a measurable function
which vanishes off the image of the prefix has the integral of its pull-back times the densities of
the stages over the domain. The domain is written as an indicator, so that the right side is an
integral over all the variables of the level `h + m`. -/
theorem lintegral_eq_lintegral_stagePrefix (hm : j₀ + m ≤ n) {f : Lv 0 → ℝ≥0∞}
    (hf : Measurable f) (hsupp : support f ⊆ pathP 0 '' domP 0) :
    ∫⁻ z, f z ∂(πs 0) = ∫⁻ x, (domP 0).indicator
      (fun x ↦ (∏ k ∈ range m, hX.stageStepWeight hL 𝔫 V₀ k (pathP (k + 1) x)) * f (pathP 0 x)) x
        ∂(πs m) := by
  have hj : ∀ {k}, k < m → j₀ + k < n := fun hk ↦ (Nat.add_lt_add_left hk _).trans_le hm
  have hstep : ∀ k < m, Measurable (hX.stageStep hL 𝔫 V₀ k) :=
    fun _ hk ↦ hN.measurable_stageStep hc hX hL (hj hk) V₀
  have hpath : ∀ {k}, k ≤ m → Measurable (pathP k) := fun hk ↦
    measurable_chain (X := Lv) (Φ := pathP) (f := hX.stageStep hL 𝔫 V₀)
      (chainComp_self _ _) (fun _ hk ↦ chainComp_of_lt _ hk) hstep hk
  have hdom : MeasurableSet (domP 0) :=
    measurableSet_chainDomain (X := Lv) (Φ := pathP) (f := hX.stageStep hL 𝔫 V₀)
      (D := hX.stageStepSet hL 𝔫 V₀) (chainComp_self _ _) (fun _ hk ↦ chainComp_of_lt _ hk)
      hstep (fun _ hk ↦ hX.measurableSet_stageStepSet hL 𝔫 (hj hk) V₀) 0
  have hweight : Measurable fun x ↦
      ∏ k ∈ range m, hX.stageStepWeight hL 𝔫 V₀ k (pathP (k + 1) x) :=
    Finset.measurable_prod _ fun k hk ↦
      (hN.measurable_stageStepWeight hc hX hL (hj (mem_range.1 hk)) V₀).comp
        (hpath (mem_range.1 hk))
  rw [lintegral_indicator hdom,
    (hN.isChangeOfVariables_stagePrefix hc hX hL V₀ m hm).1.lintegral_comp hweight.aemeasurable
      hf.aemeasurable]
  exact (setLIntegral_eq_of_support_subset hsupp).symm

end CoreLean.WilsonLoop.MinimiserConstants.IsStageNumbers

namespace CoreLean.WilsonLoop.MinimiserConstants

open GaugeGroup LieSpace Label Label.IsSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ} {eMc : ℕ} {𝔫 : StageNumbers C G}
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

local notation "j₀" => (P.oldOrder n)
local notation "Lv" => (fun i : ℕ ↦ ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (j₀ + i))
local notation "πs" => (fun i : ℕ ↦ ℓ.stageChainMeasure P.toOperationParams X 𝔫.cubeTest.hG
  (j₀ + i))
local notation "Vk[" V "," k "]" => (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V k)

/-- **The integral over the shell at the marked stage in the old Haar variables** (the volume
estimate in the proof of Supplement `eq:excess-tests`, by `eq:stage-jac` and Core
`eq:stage-jacobian`). Let `f ≤ 1` be a measurable function of the old fields, the variables of the
level `h` of the chain, and `i = h + m < n`. Suppose that every point with `f ≠ 0` has the fields
of a datum `V` whose successive data `V^{(k)}`, `k ≤ m`,

* agree with the fixed datum `V₀` on the bonds which the stage `h + k` reads outside its variables;
* have nonzero `φ_k` and `χ'_{h+k}`, the soft tests of the stage;

and that the largest logarithm of the stage `i` at `V^{(m)}` lies in `[δ, δ + η]`, with
`δ + η ≤ a₈`. Then the integral of `f` is at most `#D*_i 𝖽 (η / δ)`, `𝖽 = dim 𝔤`, times a constant
per bond of the stages `h, …, i`.

The sharp test of the marked stage may fail on the support, and nothing is asked of the later
stages. The bound is uniform in the fixed datum `V₀`. The gauge averages of the stages and the
relative weights of the source are not part of this statement. -/
theorem IsStageNumbers.lintegral_stageLogPeak_old_le
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (V₀ : Data G C.toScales) (m : ℕ)
    (hm : P.oldOrder n + m < n) (δ η : ℝ) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hR : δ + η ≤ fluctCoordRadius 𝔫.cubeTest.r C.L)
    (f : Lv 0 → ℝ≥0∞) (hf : Measurable f) (hf1 : ∀ z, f z ≤ 1)
    (hsupp : ∀ z, f z ≠ 0 → ∃ V : Data G C.toScales,
      z ∈ ℓ.stageChainFieldSet P.toOperationParams X 𝔫.cubeTest.hG (j₀ + 0) V ∧
      (∀ k ≤ m, ∀ hk : j₀ + k < n,
        Set.EqOn V₀.toBond Vk[V,k].toBond (hX.stageDataReadBonds hL k hk) ∧
        hX.stageFactor hL 𝔫 k hk Vk[V,k] ≠ 0 ∧ hX.stageDeviationTest hL 𝔫 k hk Vk[V,k] ≠ 0) ∧
      hX.stageLogPeak hL 𝔫 m hm Vk[V,m] ∈ Set.Icc δ (δ + η)) :
    ∫⁻ z, f z ∂(πs 0) ≤
      ENNReal.ofReal ((#(ℓ.stageStarBonds P.toOperationParams X (j₀ + m) hm) : ℝ) *
          (finrank ℝ (LieSpace 𝔫.cubeTest.hG) : ℝ) * (η / δ)) *
        ∏ k ∈ Ico j₀ (j₀ + m + 1),
          ENNReal.ofReal (stageBondConst 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L) ^
            (8 * (100 ^ 4 * (C.L * (C.M * C.R (k + 1))) ^ 4)) := by
  rw [hN.lintegral_eq_lintegral_stagePrefix hc hX hL V₀ (m + 1) hm hf fun z hz ↦ by
    obtain ⟨V, hzV, hV, -⟩ := hsupp z hz
    exact hN.mem_image_stagePrefix hc hX hL V₀ (m + 1) hm hzV
      fun k hk ↦ hV k (Nat.le_of_lt_succ hk)]
  set path := chainComp (X := Lv) (hX.stageStep hL 𝔫 V₀) (m + 1) with hpath
  set w := (chainDomain (X := Lv) path (hX.stageStepSet hL 𝔫 V₀) 0).indicator fun x ↦
    (∏ k ∈ range (m + 1), hX.stageStepWeight hL 𝔫 V₀ k (path (k + 1) x)) * f (path 0 x)
  -- on the support of the pull-back, the datum at the marked stage has the variables of
  -- integration as its logarithmic coordinates
  have hdata : ∀ x, ∃ W : Data G C.toScales, w x ≠ 0 →
      hX.stageLogPeak hL 𝔫 m hm W ∈ Set.Icc δ (δ + η) ∧
      ∀ b ∈ ℓ.stageStarBonds P.toOperationParams X (j₀ + m) hm, ∀ h,
        hX.stageCoordinate hL 𝔫 m hm W b =
          val (G := G) (hG := 𝔫.cubeTest.hG) (x ⟨Sum.inr ⟨j₀ + m, b⟩, h⟩) := by
    intro x
    by_cases hx : w x = 0
    · exact ⟨V₀, fun h ↦ (h hx).elim⟩
    obtain ⟨hxD, hx⟩ := Set.indicator_apply_ne_zero.1 hx
    obtain ⟨V, hzV, hV, hpeak⟩ := hsupp _ (right_ne_zero_of_mul hx)
    have hfield := hN.stagePrefix_mem_stageChainFieldSet hc hX hL V₀ (m + 1) hm hxD hzV
      (fun k hk hk' ↦ (hV k (Nat.le_of_lt_succ hk) hk').1) m.le_succ
    have hlast := hxD m (mem_Ico.2 ⟨m.zero_le, m.lt_succ_self⟩)
    rw [chainComp_of_lt _ m.lt_succ_self, comp_apply, chainComp_self] at hfield
    rw [hpath, chainComp_self] at hlast
    exact ⟨_, fun _ ↦ ⟨hpeak, hN.stageCoordinate_eq_of_stageStep_mem hc hX hL hm
      (hV m le_rfl hm).1 x hlast hfield (hV m le_rfl hm).2.2⟩⟩
  choose W hW using hdata
  refine hN.lintegral_stageLogPeak_prefix_le hc hX hL m hm W δ η hδ hη hR w fun x hx ↦
    ⟨⟨fun _ ↦ V₀, fun k ↦ path (k + 1) x, ?_⟩, ?_, hW x hx⟩
  · exact (Set.indicator_le_self _ _ _).trans (mul_le_of_le_one_right' (hf1 _))
  · exact (hN.isChangeOfVariables_stagePrefix hc hX hL V₀ (m + 1) hm).2 x
      (Set.indicator_apply_ne_zero.1 hx).1

end CoreLean.WilsonLoop.MinimiserConstants
