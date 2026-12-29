module

public import CoreLean.WilsonLoop.Core.BoxShellWeight
public import CoreLean.WilsonLoop.Core.ComponentSupport
public import CoreLean.WilsonLoop.Core.MinimiserComparison
public import CoreLean.WilsonLoop.Core.OldRegionAction
public import CoreLean.WilsonLoop.Core.OldRegionDistance
public import CoreLean.WilsonLoop.Core.OperationLocality
public import CoreLean.WilsonLoop.Core.PlaquetteComparison
public import CoreLean.WilsonLoop.Core.RegularDataLayers
public import CoreLean.WilsonLoop.Core.RegularDataPerturbation
public import CoreLean.WilsonLoop.Core.SequenceSiteDistanceLayers
public import CoreLean.WilsonLoop.Core.SmallerSupportExistence
public import CoreLean.WilsonLoop.Core.StageInvariance
public import CoreLean.WilsonLoop.Core.StepWordExpansion

/-!
# The configurations of a term in the old region — `lem:old-region-configuration`

In the old region `W_h` of a small and old component of a label, every critical configuration `U`
of a larger sequence of domains whose averages are those of the data `D_h` near `W_h` is, up to a
gauge transformation, `e^{ia₀𝓗''}U_{h,1/2}`, where `U_{h,1/2}` is the minimal configuration for
`D_h` on `Y_h = W_h^{∼3}` (`Label.boxHalfMinimiser`) and `𝓗''` decays across the layers of `W_h`
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:old-region-configuration`,
`eq:old-region-field`).

The averages of `U` on the layers of the sequence `𝒮` localised to `Y_h` are `e^{iB}D_h` with
`B = 0` near `W_h`.  By `prop:comparison` with the sequence `𝒮` on both sides, `U` is on `Y_h` a
gauge transform of the move of `U_{h,1/2}` for `B`, and the form of the move is of the size
`e^{-δ₂d'/2}‖B‖`, `d'` the weighted distance to the bonds with `B ≠ 0`.  From a site of `W_h` in the
layer `j`, a path to these bonds crosses the layers `j < i < h`, and then the layer of cubes of
`𝗋_{h+1}` between `W_h` and `(W_h^{∼1})ᶜ`.  With `eq:old-region-action` for a field with this form
(`Core/OldRegionAction.lean`) the weighted actions of `U` and `U_{h,1/2}` in `W_h` are close.

## Main definitions

* `Label.IsOldRegionConfig`: the three properties of `U` in the lemma.
* `Label.HasOldRegionForm`: `U` is on `Y_h ∩ W⁺` a gauge transform of `e^{ia₀𝓗''}V`, with the
  bounds of `eq:old-region-field`, and equals `V` at the bonds of `W_h^{∼1}` with no end in `Ω₁`.
* `Label.HasOldRegionActionBounds`: the bounds of `eq:old-region-action` for `U` and `V`.

## Main statements

* `Label.IsSmallOld.sc_boxHalfSeq_of_mem_oldLayer`: the scales of `𝒮` in `W_h` are those of the
  label.
* `Label.IsSmallOld.rowDistGE_boxHalfSeq`: the distance `d'` from `W_h`.
* `Label.IsSmallOld.plaqDev_le_of_mem_oldLayer`: the plaquettes in `W_h` of a field of `𝔘_{Y_h}(α)`.
* `Label.HasOldRegionForm.hasOldRegionActionBounds`: `eq:old-region-action` for a field of this
  form.
* `MinimiserConstants.IsMinimalOrbit.exists_oldRegionField`: **`eq:old-region-field`**.
* `MinimiserConstants.IsMinimalOrbit.exists_oldRegionAction`: **`eq:old-region-field` and
  `eq:old-region-action`** at the same numbers.

## Implementation notes

* The class of `U`.  The Core takes `U ∈ 𝔘(a^v_0)`.  Here `U` is critical in the class `𝔘(a₀)` of
  `prop:comparison` as it is in Lean (`ComparisonConstants.a₀`), a number which depends on the group
  and `L` only.  The regularity of the averages of `U` comes from that of `D_h`, as in the Core:
  they are `e^{iB}D_h` (`exists_isRegularData_expMul`), so that the class is not made smaller.  The
  theorems have `2 B₃ a ≤ a₀`, so that the configurations of the class `𝔘(2 B₃ a_⋆)`, which the last
  sentence of the lemma uses, belong to `𝔘(a₀)`.
* **The last sentence of the lemma**, that the configurations `c^{(m)}_X[U]` of `def:label-data`
  have the three properties, is in `Core/OldRegionStages.lean`
  (`HasSupportMovedMinimiser.exists_isOldRegionConfig_realLabelConfig`).
* The constants.  The Core has `‖B‖ ≤ 4 C_d L² B₃ a_⋆` and
  `ω_o = 64 B₆ c₁(½, δ₂) C_d L² B₃ a_⋆ e^{-½δ₂(LMR_{h+1}-2)}`.  Here `‖B‖ ≤ β` for any `β` below a
  threshold, and `ω_o = C β e^{-½δ₂ LMR_{h+1}}`, with the rate `δ₂` of numbers `Q` at which
  `prop:comparison` holds (`ComparisonConstants.ComparesAt`), which can be taken to be that of
  `thm:background-field` (`exists_isTorusBackgroundField_comparesAt`), and a number `C` which
  depends on the group, `L`, `K` and `Q`.
* The bonds.  `B = 0` is asked at the bonds of the layers whose first end lies in `W_h^{∼1}`; the
  Core has it at the bonds with an end in `W_h^{∼1}`.
* The plaquettes.  A plaquette based in the layer `j` of `W_h` may have a corner outside `Ω_j`, in
  `Ω_{j-1}`, where `def:regular-fields` bounds it by `B₃ a_⋆ (a₀/a_{j-1})²`; so the constant of the
  plaquettes is `L² B₃ a_⋆`.

## References

* Core, `lem:old-region-configuration`, `eq:old-region-field`, `def:box-fluctuation`(v),
  `eq:old-region-action`, `prop:comparison`, `eq:comparison`, `lem:distance`(ii),
  `thm:background-field`(iii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open _root_.CoreLean.GaugeGroup CubeGrid

/-! ### The sequence of the box in the old region -/

namespace Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G}

include hX

namespace IsSmallOld

include hL

/-- **The scales of the sequence of the box in `W_h` are those of the label** (Core, the proof of
`lem:old-region-configuration`: "the layers of `𝒮` in `W_h` are those of the label"). -/
theorem sc_boxHalfSeq_of_mem_oldLayer {j : ℕ} (hj : j ≤ P.oldOrder n) {x : Site C.size}
    (hx : x ∈ ℓ.oldLayer P.toOperationParams X j) :
    (ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x = j := by
  obtain ⟨hxW, hxj, hxj'⟩ := mem_oldLayer.1 hx
  refine ((ℓ.boxHalfSeq P X 𝔫).mem_sdiff_iff_eq_sc.1 (mem_sdiff.2 ⟨?_, fun h ↦
    hxj' (DomainSeq.localisedSeq_Ω_subset _ h)⟩)).symm
  obtain _ | j := j
  · rw [DomainSeq.Ω_zero]
    exact mem_univ x
  · exact hX.mem_boxHalfSeq_Ω_succ hL hj (oldNbhd_mono (by norm_num) hxW) hxj

/-- **The centre of the block of a site of `W_h`** lies in the same layer of `W_h`, a union of cubes
of `𝗋_{h+1}`. -/
theorem bc_boxHalfSeq_mem_oldNbhd {j : ℕ} (hj : j ≤ P.oldOrder n) {x : Site C.size}
    (hx : x ∈ ℓ.oldLayer P.toOperationParams X j) :
    SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq x ∈ ℓ.oldNbhd X (P.oldOrder n) 0 ∧
      SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq x ∉
        (ℓ.boxHalfSeq P X 𝔫).Ω (j + 1) := by
  have hsc := hX.sc_boxHalfSeq_of_mem_oldLayer hL (𝔫 := 𝔫) hj hx
  have hhk : P.oldOrder n + 1 ≤ C.k := hX.oldOrder_lt.trans_le ℓ.ord_le
  rw [DomainSeq.bc_toDomSeq_eq_centre_cubeOf]
  constructor
  · refine (((isUnion_oldNbhd hX.oldOrder_lt 0).of_dvd ((C.cells_side_dvd_r _).trans
      (C.r_side_dvd_r_of_le ?_ hhk))).mem_iff_centre x).1 (mem_oldLayer.1 hx).1
    omega
  · have h := (ℓ.boxHalfSeq P X 𝔫).mem_sdiff_sc ((C.cells ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc x)
      ((ℓ.boxHalfSeq P X 𝔫).toDomSeq.sc_le x)).centre ((C.cells _ _).cubeOf x))
    rw [(DomainSeq.sc_centre_cubeOf le_rfl).trans hsc] at h
    exact (mem_sdiff.1 h).2

/-- **The sites next to `W_h` lie in the last domain of the sequence of the box**: they lie in
`W_h^{∼1}`, and `X ∖ Ω_h ⊆ W_h`. -/
theorem mem_boxHalfSeq_Ω_oldOrder {x y : Site C.size} (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 0)
    (hy : y ∉ ℓ.oldNbhd X (P.oldOrder n) 0) (hxy : Blocks.dinf x y ≤ 1) :
    y ∈ (ℓ.boxHalfSeq P X 𝔫).Ω (P.oldOrder n) := by
  have hy₁ := hX.mem_oldNbhd_succ_of_dinf_le_one hx hxy
  have hyΩ : y ∈ ℓ.Ω (P.oldOrder n) := by
    by_contra h
    exact hy (hX.sdiff_Ω_oldOrder_subset (mem_sdiff.2
      ⟨hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num) hy₁, h⟩))
  have h₁ := hX.isActive.one_le_oldOrder
  obtain ⟨m, hm⟩ : ∃ m, P.oldOrder n = m + 1 := ⟨P.oldOrder n - 1, by omega⟩
  have h := hX.mem_boxHalfSeq_Ω_succ hL (𝔫 := 𝔫) (j := m) (by omega)
    (oldNbhd_mono (by norm_num) hy₁) (hm ▸ hyΩ)
  rwa [← hm] at h

/-- **The distance `d'` from the old region to the bonds of `B`** (Core, the proof of
`lem:old-region-configuration`): if `B = 0` at the bonds of the layers with the first end in
`W_h^{∼1}`, the weighted distance of the sequence of the box from the centre of the block of a site
of `W_h` in the layer `j` to the bonds with `B ≠ 0` is at least
`L M R_{h+1} + (1 - L⁻¹) 27 M_c (h - j - 1)`. -/
theorem rowDistGE_boxHalfSeq {E : Type*} [Zero E]
    {B : (i : ℕ) → Fin 4 × Site (C.cellNum i) → E}
    (hB : ∀ i (hi : i ≤ C.k), ∀ b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds i hi,
      (C.cells i hi).centre b.2 ∈ ℓ.oldNbhd X (P.oldOrder n) 1 → B i b = 0)
    {j : ℕ} (hj : j ≤ P.oldOrder n) {x : Site C.size}
    (hx : x ∈ ℓ.oldLayer P.toOperationParams X j) :
    (ℓ.boxHalfSeq P X 𝔫).RowDistGE B (C.L * C.M * C.R (P.oldOrder n + 1) +
        (1 - (C.L : ℝ)⁻¹) * (((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) *
          ((P.oldOrder n - j - 1 : ℕ) : ℝ)))
      (SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq x) := by
  intro i hi b hb hBb
  obtain ⟨hyW, hyj⟩ := hX.bc_boxHalfSeq_mem_oldNbhd hL (𝔫 := 𝔫) hj hx
  have hb₁ : (C.cells i hi).centre b.2 ∉ ℓ.oldNbhd X (P.oldOrder n) 1 := fun h ↦
    hBb (hB i hi b hb h)
  have hLpos : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hdist := distGE_oldNbhd hX.oldOrder_lt 0 1 _ hyW _ (mem_compl.2 hb₁)
  refine le_trans ?_ ((ℓ.boxHalfSeq P X 𝔫).dinf_div_pow_add_le_siteDist
    (hX.oldOrder_lt.le.trans ℓ.ord_le) (ℓ.boxHalfSeq_Ω_succ_oldOrder P X 𝔫)
    (fun u hu v hv ↦ hX.mem_boxHalfSeq_Ω_oldOrder hL hu hv) hyW
    (fun h ↦ hb₁ (oldNbhd_mono (Nat.zero_le 1) h)) hyj)
  gcongr
  rw [le_div_iff₀ (by positivity)]
  have h : C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) ≤ Blocks.dinf
      (SmallFieldBlocks.bc (ℓ.boxHalfSeq P X 𝔫).toDomSeq x) ((C.cells i hi).centre b.2) := by
    omega
  calc (C.L : ℝ) * C.M * C.R (P.oldOrder n + 1) * (C.L : ℝ) ^ P.oldOrder n
      = ((C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) : ℕ) : ℝ) := by
        push_cast
        ring
    _ ≤ _ := by exact_mod_cast h

/-- **The plaquettes in `W_h` of a field of `𝔘_{Y_h}(α)`** (Core, the proof of
`lem:old-region-configuration`): a plaquette in `W⁺` based in the layer `j` of `W_h` has its
corners in `Y_h ∩ W⁺ ∩ Ω_{j-1}` (`eq:separation`), so it is at most
`α (a₀/a_{j-1})² = L² α (a₀/a_j)²`. -/
theorem plaqDev_le_of_mem_oldLayer [NeZero N] {hG : G.LieInput} {α : ℝ} (hα : 0 ≤ α)
    {U : SupportField G (ℓ.boxHalfSites P X)}
    (hU : U ∈ regularFields (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X) hG α)
    (F : GField G C.size) {j : ℕ} (hj : j ≤ P.oldOrder n) {x : Site C.size}
    (hx : x ∈ ℓ.oldLayer P.toOperationParams X j) (hxi : x ∈ ℓ.oldInner P.toOperationParams X)
    {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (plaqDev (U.extend F) (x, μ, ν) : ℝ) ≤
      (C.L : ℝ) ^ 2 * α * (C.spacing 0 / C.spacing j) ^ 2 := by
  have hjk : j ≤ C.k := hj.trans (hX.oldOrder_lt.le.trans ℓ.ord_le)
  have hxW := (mem_oldLayer.1 hx).1
  have hnear : ∀ z ∈ plaqCorners x μ ν, Blocks.dinf x z ≤ 1 := fun z hz ↦
    dinf_le_one_of_mem_plaqCorners hμν (mem_plaqCorners_self x μ ν) hz
  have hcorner : ∀ z ∈ plaqCorners x μ ν, z ∈ ℓ.boxHalfSites P X := fun z hz ↦
    mem_inter.2 ⟨oldNbhd_mono (by norm_num) (hX.mem_oldNbhd_succ_of_dinf_le_one hxW (hnear z hz)),
      (mem_oldInner.1 hxi).2 μ ν hμν hz⟩
  have hL₁ : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
  obtain _ | i := j
  · refine (plaqDev_extend_le_of_mem_regularFields _ hG hα hU F hjk fun z hz ↦
      mem_inter.2 ⟨hcorner z hz, ?_⟩).trans ?_
    · rw [DomainSeq.Ω_zero]
      exact mem_univ z
    · gcongr
      exact le_mul_of_one_le_left hα hL₁
  · refine (plaqDev_extend_le_of_mem_regularFields _ hG hα hU F (j := i) (by omega) fun z hz ↦
      mem_inter.2 ⟨hcorner z hz, ?_⟩).trans_eq ?_
    · -- the separation of `Ω_{i+1}` from the complement of `Ω_i`
      obtain rfl | hi := Nat.eq_zero_or_pos i
      · rw [DomainSeq.Ω_zero]
        exact mem_univ z
      have hxΩ : x ∈ (ℓ.boxHalfSeq P X 𝔫).Ω (i + 1) :=
        hX.mem_boxHalfSeq_Ω_succ hL hj (oldNbhd_mono (by norm_num) hxW) (mem_oldLayer.1 hx).2.1
      by_contra hz'
      have h := (ℓ.boxHalfSeq P X 𝔫).sep i hi hjk z (mem_compl.2 hz') x hxΩ
      have := hnear z hz
      rw [Blocks.dinf_comm] at this
      omega
    · rw [← C.spacing_zero_div_succ_sq_mul i]
      ring

omit hL in
/-- **The other plaquettes of `W_h` have only bonds of layer zero** (Core, `def:label`, the action,
and `lem:old-region-configuration`): the corners of the plaquettes based at a site of `W_h` outside
`oldInner` lie in `W_h^{∼1}` and not in `Ω₁`, since `W⁺` contains the sites near `Ω₁`. -/
theorem mem_oldNbhd_and_notMem_Ω_of_notMem_oldInner {x : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 0) (hxi : x ∉ ℓ.oldInner P.toOperationParams X)
    {μ ν : Fin 4} (hμν : μ ≠ ν) {z : Site C.size} (hz : z ∈ plaqCorners x μ ν) :
    z ∈ ℓ.oldNbhd X (P.oldOrder n) 1 ∧ z ∉ ℓ.Ω 1 := by
  have hxz := dinf_le_one_of_mem_plaqCorners hμν (mem_plaqCorners_self x μ ν) hz
  refine ⟨hX.mem_oldNbhd_succ_of_dinf_le_one hx hxz, fun hzΩ ↦ hxi (mem_oldInner.2
    ⟨hx, fun μ' ν' hμν' y hy ↦ ℓ.hasCollar_supportPlus y z hzΩ ?_⟩)⟩
  have h₁ := dinf_le_one_of_mem_plaqCorners hμν' hy (mem_plaqCorners_self x μ' ν')
  have h₂ := Blocks.dinf_triangle y x z
  have h₃ := C.L_pos
  omega

end IsSmallOld

/-! ### The form of a configuration in the old region -/

section Form

omit hX

variable (ℓ) in
/-- **The form of `eq:old-region-field`** (Core, `lem:old-region-configuration`): on the bonds of
`Y_h ∩ W⁺`, `Y_h = W_h^{∼3}`, the field `U` is `(e^{ia₀𝓗''}V)^{w''}`, with a gauge transformation
`w''` and a form `𝓗''` with values in `𝔤`; at the bonds of `W_h^{∼1}` with no end in `Ω₁`, which
are bonds of layer zero, `U = V` (both are the prescribed data there); and in `W_h` the field `V`
and the form have the bounds `Label.HasOldRegionBounds`, with the number `α` for the plaquettes of
`V` and `ω` for the form. -/
def HasOldRegionForm (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (U V : GField G C.size) (α ω : ℝ) : Prop :=
  (∃ (H : Form1 N C.size) (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site C.size → G.carrier),
    SupportField.restrict (ℓ.oldNbhd X (P.oldOrder n) 3 ∩ ℓ.supportPlus) U =
        SupportField.restrict (ℓ.oldNbhd X (P.oldOrder n) 3 ∩ ℓ.supportPlus)
          (V.spacingMove hH w) ∧
      ℓ.HasOldRegionBounds P X V.toConfig H α ω) ∧
  ∀ μ x, x ∈ ℓ.oldNbhd X (P.oldOrder n) 1 → x + unit _ μ ∈ ℓ.oldNbhd X (P.oldOrder n) 1 →
    x ∉ ℓ.Ω 1 → x + unit _ μ ∉ ℓ.Ω 1 → U μ x = V μ x

variable (ℓ) in
/-- **The bounds of `eq:old-region-action`** (Core, `lem:old-region-configuration`) for two fields
`U` and `V`, with the number `α` for the plaquettes of `V` and `ω` for the form of
`eq:old-region-field`: the weighted actions of `U` and `V` in `W_h` are close.  `N_j` is the number
of the blocks of the layer `j` of `W_h` and `λ_j` the decay `oldLayerDecay`. -/
structure HasOldRegionActionBounds [NeZero N] (P : OperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) (U V : GField G C.size) (α ω : ℝ) : Prop where
  /-- For a weight with `|w| ≤ w_j` on the layer `j`:
  `|A(w χ_{W_h}, U) - A(w χ_{W_h}, V)| ≤ 360 ∑_{j ≤ h} N_j λ_j w_j ω (√𝗇 α + 20 ω)`. -/
  weight : ∀ ⦃w : Site C.size → ℝ⦄ ⦃w₀ : ℕ → ℝ⦄, (∀ j ≤ P.oldOrder n, 0 ≤ w₀ j) →
    (∀ j ≤ P.oldOrder n, ∀ x ∈ ℓ.oldLayer P X j, |w x| ≤ w₀ j) →
    ‖weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator w) U.toConfig -
      weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator w) V.toConfig‖ ≤
      360 * (∑ j : Fin (P.oldOrder n + 1), (#(ℓ.oldLayerPoints P X j) : ℝ) *
        oldLayerDecay C.L (P.oldOrder n) j * w₀ j) * ω * (Real.sqrt N * α + 20 * ω)
  /-- For the weight `g''(·)⁻²`, the coupling function of the term, at an admissible system of
  parameters: the difference is at most `360 C_cp N g_n⁻² (L M R_{h+1})⁴ ω (√𝗇 α + 20 ω)`. -/
  coupling : ∀ ⦃φ : ℕ → Site C.size → ℝ⦄ ⦃s : StepNumbers⦄ ⦃D : ThresholdData⦄, ℓ.Separated →
    ℓ.AreCutoffs φ → s.IsAdmissible D C →
    ‖weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator
          (invCouplingSq s.g φ n)) U.toConfig -
      weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator
          (invCouplingSq s.g φ n)) V.toConfig‖ ≤
      360 * (treatedCouplingConst C.L * P.depth * (s.g n ^ 2)⁻¹ *
        (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) * ω * (Real.sqrt N * α + 20 * ω)
  /-- For the weight `1`: the difference is at most `C (L M R_{h+1})⁴ ω (√𝗇 α + 20 ω)`, with a
  number `C` which depends on `L` only. -/
  one :
    ‖weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator 1) U.toConfig -
      weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator 1) V.toConfig‖ ≤
      360 * (16 * 100 ^ 4 * (C.L : ℝ) ^ 8 * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) * ω *
        (Real.sqrt N * α + 20 * ω)

include hX in
/-- **`eq:old-region-action`** (Core, `lem:old-region-configuration`) for a field with the form of
`eq:old-region-field`: the plaquettes in `W⁺` based in `W_h` are those of `(e^{ia₀𝓗''}V)^{w''}`,
and at the others `U = V`, so that `IsSmallOld.norm_weightedAction_sub_le` and its two cases
apply. -/
theorem HasOldRegionForm.hasOldRegionActionBounds [NeZero N] {U V : GField G C.size} {α ω : ℝ}
    (h : ℓ.HasOldRegionForm P.toOperationParams X U V α ω) (hα : 0 ≤ α) (hω : 0 ≤ ω)
    (hsm : Real.sqrt N * α ≤ 1 / 512) (hωs : 2 * ω ≤ 1 / 512) :
    ℓ.HasOldRegionActionBounds P.toOperationParams X U V α ω := by
  obtain ⟨⟨H, hH, u, hU, hb⟩, hUV⟩ := h
  have hV := V.isGField_toConfig
  have hin : ∀ x ∈ ℓ.oldInner P.toOperationParams X, ∀ μ ν, μ < ν →
      plaq U.toConfig μ ν x = plaq ((expMul (C.spacing 0 : ℂ) H V.toConfig).gauge
        fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) μ ν x := fun x hx μ ν hμν ↦ by
    obtain ⟨hxW, hx⟩ := mem_oldInner.1 hx
    have h : EqOnBondsIn (ℓ.oldNbhd X (P.oldOrder n) 3 ∩ ℓ.supportPlus) U.toConfig
        (V.spacingMove hH u).toConfig :=
      eqOnBondsIn_toConfig_iff.2 fun b hb ↦ congrFun hU ⟨b, hb⟩
    refine (plaq_congr_of_bondsIn h fun z hz ↦ mem_inter.2 ⟨oldNbhd_mono (by norm_num)
      (hX.mem_oldNbhd_succ_of_dinf_le_one hxW (dinf_le_one_of_mem_plaqCorners hμν.ne
        (mem_plaqCorners_self x μ ν) hz)), hx μ ν hμν.ne hz⟩).trans ?_
    rw [← GField.toConfig_move_smul V hH]
    rfl
  have hout : ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 0, x ∉ ℓ.oldInner P.toOperationParams X →
      ∀ μ ν, μ < ν → plaq U.toConfig μ ν x = plaq V.toConfig μ ν x := fun x hx hxi μ ν hμν ↦ by
    refine plaq_congr_of_bondsIn (X := plaqCorners x μ ν) (eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_)
      Subset.rfl
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    have h₁ := hX.mem_oldNbhd_and_notMem_Ω_of_notMem_oldInner hx hxi hμν.ne h₁
    have h₂ := hX.mem_oldNbhd_and_notMem_Ω_of_notMem_oldInner hx hxi hμν.ne h₂
    exact hUV b.1 b.2 h₁.1 h₂.1 h₁.2 h₂.2
  constructor
  · intro w w₀ hw₀ hw
    exact hX.norm_weightedAction_sub_le hV hα hω hsm hωs hb hin hout hw₀ hw
  · intro φ s D hℓ hφ hs
    exact hX.norm_weightedAction_coupling_sub_le hV hα hω hsm hωs hb hin hout hℓ hφ hs
  · exact hX.norm_weightedAction_one_sub_le hV hα hω hsm hωs hb hin hout

end Form

/-! ### The configurations of the lemma -/

/-- **The three properties of a configuration `U` in `lem:old-region-configuration`** (Core), with
the sequence `𝒮` of the label localised to `Y_h = W_h^{∼3}` (`Label.boxHalfSeq`), its data `D_h`
(`Label.boxHalfData`) and a function `B` on the bonds of the layers with `‖B‖ ≤ β`:

* `U` is a field on a set `W₁` with `Y_h ∩ W⁺ ⊆ W₁ ⊆ W⁺`, critical in the class `𝔘(a₀)` for a
  sequence `D` of domains which contain those of `𝒮`;
* the averages of `U` on the layers of `𝒮` are `e^{iB}D_h`, and `B = 0` at the bonds with the first
  end in `W_h^{∼1}`.

The Core also has `U` in the axial gauge, its second property, and `B = 0` at the bonds with either
end in `W_h^{∼1}`.  These are not asked, as the conclusions do not need them; the configurations of
the label have them (`HasSupportMovedMinimiser.exists_isOldRegionConfig_realLabelConfig`). -/
structure IsOldRegionConfig [CompactSpace G.carrier] [NeZero N] (ℓ : Label C n)
    (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)
    (V : Data G C.toScales) {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq C.toScales e he R) {W₁ : Finset (Site C.size)} (V₁ : Data G C.toScales)
    (a₀ : ℝ) (U : SupportField G W₁)
    (B : (j : ℕ) → Fin 4 × Site (C.cellNum j) → LieSpace 𝔫.cubeTest.hG) (β : ℝ) : Prop where
  /-- `2L ≤ RM` for the sequence of `U`. -/
  two_mul_L_le : 2 * C.L ≤ R * C.L ^ e
  /-- The domains contain those of `𝒮`. -/
  Ω_subset : ∀ j, (ℓ.boxHalfSeq P X 𝔫).Ω j ⊆ D.Ω j
  /-- `W₁` contains the sites near the first domain. -/
  hasCollar : D.HasCollar W₁
  /-- `Y_h ∩ W⁺ ⊆ W₁`. -/
  boxHalfSites_subset : ℓ.boxHalfSites P X ⊆ W₁
  /-- `W₁ ⊆ W⁺`. -/
  subset_supportPlus : W₁ ⊆ ℓ.supportPlus
  /-- `U` is critical in the class `𝔘(a₀)`. -/
  isCritical : IsCritical 𝔫.cubeTest.hr D W₁ 𝔫.cubeTest.hG a₀ V₁ U
  /-- `‖B‖ ≤ β`. -/
  norm_le : ∀ j b, ‖LieSpace.val (B j b)‖ ≤ β
  /-- `B = 0` near `W_h`. -/
  eq_zero : ∀ j (hj : j ≤ C.k), ∀ b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds j hj,
    (C.cells j hj).centre b.2 ∈ ℓ.oldNbhd X (P.oldOrder n) 1 → B j b = 0
  /-- The averages of `U` are `e^{iB}D_h`. -/
  averages_eqOnLayers : (Data.averages 𝔫.cubeTest.hr (U.extend 1)).EqOnLayers
    (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X)
    (Data.expMul 𝔫.cubeTest.hG B (ℓ.boxHalfData P X V))

end Label

/-! ### The comparison -/

namespace Label

section Continuation

variable {N : ℕ} [NeZero N] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}
  [CompactSpace G.carrier] {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝔫 : StageNumbers C G}

/-- **A field with the prescribed data of layer zero, continued by them, equals them at the bonds of
`W_h^{∼1}` with no end in `Ω₁`** (Core, `def:label`, the action): at a bond in its support the
field is its average of the order `0`, and at the others it is the continuation. -/
theorem extend_background_eq_of_eqOnLayers {W₁ : Finset (Site C.size)} (hW₁ : W₁ ⊆ ℓ.supportPlus)
    (U : SupportField G W₁) {V V' : Data G C.toScales}
    (h : (Data.averages 𝔫.cubeTest.hr (U.extend 1)).EqOnLayers (ℓ.boxHalfSeq P X 𝔫)
      (ℓ.boxHalfSites P X) V') {μ : Fin 4} {x : Site C.size}
    (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 1) (hx' : x + unit _ μ ∈ ℓ.oldNbhd X (P.oldOrder n) 1)
    (hΩ : x ∉ (ℓ.boxHalfSeq P X 𝔫).Ω 1 ∧ x + unit _ μ ∉ (ℓ.boxHalfSeq P X 𝔫).Ω 1)
    (hV : V'.background μ x = V.background μ x) :
    U.extend V.background μ x = V.background μ x := by
  by_cases hb : (μ, x) ∈ bondsIn W₁
  · obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    have hY : (μ, x) ∈ bondsIn (ℓ.boxHalfSites P X) := mem_bondsIn.2
      ⟨mem_inter.2 ⟨oldNbhd_mono (by norm_num) hx, hW₁ h₁⟩,
        mem_inter.2 ⟨oldNbhd_mono (by norm_num) hx', hW₁ h₂⟩⟩
    have h₀ := h.background_apply_eq hY hΩ
    rw [Data.background_averages] at h₀
    exact (SupportField.extend_congr _ 1 U hb).trans (h₀.trans hV)
  · exact SupportField.extend_of_notMem _ _ hb

end Continuation

end Label

namespace MinimiserConstants

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **`eq:old-region-field`** (Core, `lem:old-region-configuration`).  For a compact connected
group, numbers `K` at which `thm:minimiser` holds and numbers `Q` at which `prop:comparison` holds
at the block size and the width of `K` (`ComparisonConstants.ComparesAt`) there are numbers
`a, ρ > 0` and `C ≥ 0`, and a bound `eMc₀` of the exponent of the block size `M_c`, with the
following property, with the cutoff `a₀` of `Q` and at the rate `δ = ½ δ₂` for the rate `δ₂` of
`Q`.

Let `X` be a small and old component of a label, `h` its order, `Y_h = W_h^{∼3}`, `𝒮` the sequence
of the label localised to `Y_h`, and let the data `D_h` be regular on `Y_h ∩ W⁺` with the constant
`a_⋆ ≤ a`, so that `U_{h,1/2}` is defined.  Let `U` have the properties of the lemma
(`Label.IsOldRegionConfig`): it is critical in the class `𝔘(a₀)` of a sequence of domains which
contain those of `𝒮`, on a set `W₁` with
`Y_h ∩ W⁺ ⊆ W₁ ⊆ W⁺`, and its averages on the layers of `𝒮` are `e^{iB}D_h`,
where `‖B‖ ≤ β ≤ ρ`, and `B = 0` at the bonds with the first end in `W_h^{∼1}`.  Then on `Y_h ∩ W⁺`

`U = (e^{ia₀𝓗''}U_{h,1/2})^{w''}`,

the two fields, continued by the prescribed data of layer zero, agree at the bonds of `W_h^{∼1}`
with no end in `Ω₁`, and at the plaquettes in `W⁺` based in the layer `j ≤ h` of `W_h` one has
`a_j‖𝓗''‖ + a_j²‖∇𝓗''‖ ≤ λ_j ω_o`, `λ_j = L^{-16 max{h-j-2, 0}}`, `ω_o = C β e^{-δ L M R_{h+1}}`,
and `|U_{h,1/2}(∂p) - 1| ≤ L² B₃ a_⋆ (a₀/a_j)²` (`Label.HasOldRegionForm`).

`a₀` is the number of `prop:comparison` (`Q.a₀`).  By `2 B₃ a ≤ a₀` the class `𝔘(2 B₃ a_⋆)` lies
in `𝔘(a₀)`, and by the two bounds after it `eq:old-region-action` applies
(`exists_oldRegionAction`).  The Core's rate `δ₂` is that of `thm:background-field`; numbers `Q`
at that rate exist (`exists_isTorusBackgroundField_comparesAt`). -/
theorem IsMinimalOrbit.exists_oldRegionField [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ (a ρ C : ℝ) (eMc₀ : ℕ), 0 < a ∧ a ≤ K.a₁v ∧ 2 * (K.B₃ * a) ≤ Q.a₀ ∧
      Real.sqrt N * ((L : ℝ) ^ 2 * (K.B₃ * a)) ≤ 1 / 512 ∧ 0 < ρ ∧ 0 ≤ C ∧
      2 * (C * ρ) ≤ 1 / 512 ∧
      ∀ ⦃T : CubeSystem⦄ ⦃n : ℕ⦄ ⦃ℓ : Label T n⦄ ⦃P : ROperationParams⦄
        ⦃X : Finset (T.pi n ℓ.ord_le).Idx⦄ ⦃𝔫 : StageNumbers T G⦄ ⦃eMc : ℕ⦄,
        eMc₀ ≤ eMc → 𝔫.MinimiserSetting K hr hG eMc → 28 ≤ T.L →
        ℓ.IsSmallOld P.toOperationParams X → P.aStar ≤ a →
        ∀ ⦃V : Data G T.toScales⦄, ℓ.IsBoxHalfRegular P X 𝔫 V →
        ∀ ⦃e : ℕ⦄ ⦃he : e ≤ T.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq T.toScales e he R⦄
          ⦃W₁ : Finset (Site T.size)⦄ ⦃V₁ : Data G T.toScales⦄ ⦃U : SupportField G W₁⦄
          ⦃B : (j : ℕ) → Fin 4 × Site (T.cellNum j) → LieSpace 𝔫.cubeTest.hG⦄ ⦃β : ℝ⦄,
          ℓ.IsOldRegionConfig P X 𝔫 V D V₁ Q.a₀ U B β → β ≤ ρ →
          ℓ.HasOldRegionForm P.toOperationParams X (U.extend V.background)
            ((ℓ.boxHalfMinimiser P X 𝔫 V).extend V.background) ((L : ℝ) ^ 2 * (K.B₃ * P.aStar))
            (C * β * Real.exp (-(Q.δ₂ / 2 * (L * T.M * T.R (P.oldOrder n + 1))))) := by
  have hL := K.one_lt_L
  have hL₁ : (1 : ℝ) < L := by exact_mod_cast hL
  have hB₃ := K.B₃_pos
  have hδ := half_pos Q.δ₂_pos
  obtain ⟨ϱ, C, hC, hcomp⟩ :=
    hQ.exists_isComparisonMove_and_mem_orbit (by have := K.twentyOne_mul_le_R₂; omega)
  obtain ⟨c, C', hc, hC', hdata⟩ := exists_isRegularData_expMul hr hG L
  have hC'₀ : 0 < C' := by linarith
  -- the bound `t` of `B₃ a_⋆`
  obtain ⟨t, ht, ht₁, ht₂, ht₃, ht₄⟩ : ∃ t : ℝ, 0 < t ∧ 2 * t ≤ Q.a₀ ∧
      (L : ℝ) ^ 2 * t ≤ regAvgSmallConst G r L ∧ 2 * ((L : ℝ) ^ 2 * t) ≤ Q.εMax ∧
      Real.sqrt N * ((L : ℝ) ^ 2 * t) ≤ 1 / 512 := by
    have hc₂ := regAvgSmallConst_pos G hr.pos (zero_lt_one.trans hL)
    have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 2 * t < Q.a₀ ∧
        (L : ℝ) ^ 2 * t < regAvgSmallConst G r L ∧ 2 * ((L : ℝ) ^ 2 * t) < Q.εMax ∧
        Real.sqrt N * ((L : ℝ) ^ 2 * t) < 1 / 512 := by
      have key : ∀ (f : ℝ → ℝ) {b : ℝ}, Continuous f → f 0 = 0 → 0 < b →
          ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), f t < b := fun f b hf h₀ hb ↦
        (hf.tendsto' 0 0 h₀).mono_left nhdsWithin_le_nhds |>.eventually (gt_mem_nhds hb)
      exact (key (2 * ·) (by fun_prop) (by simp) Q.a₀_pos).and
        ((key ((L : ℝ) ^ 2 * ·) (by fun_prop) (by simp) hc₂).and
        ((key (fun t ↦ 2 * ((L : ℝ) ^ 2 * t)) (by fun_prop) (by simp) Q.εMax_pos).and
        (key (fun t ↦ Real.sqrt N * ((L : ℝ) ^ 2 * t)) (by fun_prop) (by simp) (by norm_num))))
    obtain ⟨t, ⟨h₁, h₂, h₃, h₄⟩, ht⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨t, ht, h₁.le, h₂.le, h₃.le, h₄.le⟩
  -- the block size
  have hθ : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL₁)
  obtain ⟨eMc₀, heMc₀⟩ : ∃ m : ℕ, max ϱ (16 * Real.log L / (Q.δ₂ / 2 * (1 - (L : ℝ)⁻¹))) ≤
      (27 * L ^ m : ℕ) := by
    obtain ⟨m, hm⟩ := exists_nat_ge (max ϱ (16 * Real.log L / (Q.δ₂ / 2 * (1 - (L : ℝ)⁻¹))))
    refine ⟨m, hm.trans ?_⟩
    exact_mod_cast (Nat.lt_pow_self hL).le.trans (Nat.le_mul_of_pos_left _ (by omega))
  -- the bound `c'` of `a_⋆` and `‖B‖`, for the regularity of `e^{iB}D_h`
  obtain ⟨c', hc', hc'₁, hc'₂⟩ : ∃ c' : ℝ, 0 < c' ∧ c' ≤ c ∧ C' * c' ≤ Q.εMax :=
    ⟨min c (Q.εMax / C'), lt_min hc (div_pos Q.εMax_pos hC'₀), min_le_left _ _,
      (le_div_iff₀' hC'₀).1 (min_le_right _ _)⟩
  have hBa' : K.B₃ * min (min K.a₁v (t / K.B₃)) c' ≤ t :=
    (le_div_iff₀' hB₃).1 ((min_le_left _ _).trans (min_le_right _ _))
  refine ⟨min (min K.a₁v (t / K.B₃)) c', min (min Q.ρ c') (1 / (1024 * (C + 1))), C,
    eMc₀, lt_min (lt_min K.a₁v_pos (div_pos ht hB₃)) hc',
    (min_le_left _ _).trans (min_le_left _ _),
    (mul_le_mul_of_nonneg_left hBa' zero_le_two).trans ht₁, le_trans (by gcongr) ht₄,
    lt_min (lt_min Q.ρ_pos hc') (by positivity), hC, ?_, ?_⟩
  · calc 2 * (C * min (min Q.ρ c') (1 / (1024 * (C + 1))))
        ≤ 2 * ((C + 1) * (1 / (1024 * (C + 1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (le_add_of_nonneg_right zero_le_one)
            (min_le_right _ _) (by have := Q.ρ_pos; positivity) (by positivity)) zero_le_two
      _ = 1 / 512 := by field_simp; norm_num
  intro T n ℓ P X 𝔫 eMc heMc hS hTL hX haS V hV e he R _ D W₁ V₁ U B β hU hβ
  -- the tests have the numbers of `K`
  obtain rfl : T.L = L := hS.L_eq
  obtain rfl : 𝔫.cubeTest.r = r := hS.r_eq
  obtain rfl : 𝔫.cubeTest.eMc = eMc := hS.eMc_eq
  have hpow : ((27 * T.L ^ eMc₀ : ℕ) : ℝ) ≤ ((27 * T.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_right T.L_pos heMc)
  replace heMc₀ := heMc₀.trans hpow
  set S := ℓ.boxHalfSeq P X 𝔫 with hSdef
  set U₀ := ℓ.boxHalfMinimiser P X 𝔫 V with hU₀
  have hfit : K.Fits S := hS.fits le_rfl (by norm_num) S
  have hmin := hS.boxHalfMinimal hX
  have haS₀ := P.aStar_pos.le
  have haS₁ : P.aStar ≤ K.a₁v := haS.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hBa : K.B₃ * P.aStar ≤ t := (mul_le_mul_of_nonneg_left haS hB₃.le).trans hBa'
  have hBa₀ : 0 ≤ K.B₃ * P.aStar := by positivity
  have hLt : (T.L : ℝ) ^ 2 * (K.B₃ * P.aStar) ≤ (T.L : ℝ) ^ 2 * t := by gcongr
  have hβ₀ : 0 ≤ β := (norm_nonneg _).trans (hU.norm_le 0 (0, 0))
  have hβρ : β ≤ Q.ρ := hβ.trans ((min_le_left _ _).trans (min_le_left _ _))
  -- the configuration `U_{h,1/2}`
  have hU₀eq : U₀ = axialMinimiser hr S (ℓ.boxHalfSites P X) hG 𝔫.𝔱 K.a₀v K.a₁v
      (ℓ.boxHalfData P X V) := by
    have h := congrFun (hmin.measurableAxialMinimiser_eq 𝔫.𝔱) (ℓ.boxHalfData P X V)
    rw [hS.a₀v_eq, hS.a₁v_eq] at h
    rw [hU₀, Label.boxHalfMinimiser, hS.a₀v_eq, hS.a₁v_eq]
    exact h
  have hX₁ : IsComparisonSetting hG hr S (ℓ.boxHalfSites P X) S
      (ℓ.boxHalfSites P X) (ℓ.boxHalfData P X V) U₀ Q
      (2 * ((T.L : ℝ) ^ 2 * (K.B₃ * P.aStar))) := by
    rw [hU₀eq]
    exact hK.isComparisonSetting_axialMinimiser hfit hfit (hS.boxHalfSupport hX)
      (hS.boxHalfSupport hX) (fun _ ↦ Subset.rfl) Subset.rfl 𝔫.𝔱 haS₀ haS₁
      (by linarith) (hLt.trans ht₂) ((mul_le_mul_of_nonneg_left hLt zero_le_two).trans ht₃) hV.1
  -- the averages `e^{iB}D_h` of `U` are regular, since `D_h` is
  have hcolY : S.HasCollar (ℓ.boxHalfSites P X) :=
    (hS.boxHalfSupport hX).hasCollar hfit.two_le_R₂_mul
  have hmax : max P.aStar β ≤ c' :=
    max_le (haS.trans (min_le_right _ _)) (hβ.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hmax₀ : 0 ≤ max P.aStar β := haS₀.trans (le_max_left _ _)
  have hreg : IsRegularData hr S (ℓ.boxHalfSites P X)
      (Data.averages hr (U.extend 1)) (C' * max P.aStar β) := by
    refine (hU.averages_eqOnLayers.isRegularData_iff hfit.two_mul_L_le hcolY).2 ?_
    exact hdata rfl S hfit.two_mul_L_le (hS.boxHalfSupport hX)
      (one_le_two.trans K.two_le_eM₁) (by have := K.twentyOne_mul_le_R₂; omega) hmax₀
      (hmax.trans hc'₁) (hV.1.mono (le_max_left _ _)) B
      fun j _ b _ _ _ ↦ (hU.norm_le j b).trans (le_max_right _ _)
  have hX₂ : IsComparisonSetting hG hr D W₁ S (ℓ.boxHalfSites P X) V₁ U Q
      (C' * max P.aStar β) :=
    { two_mul_L_le := hU.two_mul_L_le
      Ω_subset := hU.Ω_subset
      hasCollar := hU.hasCollar
      W_subset := hU.boxHalfSites_subset
      isCritical := hU.isCritical
      ε_nonneg := by positivity
      ε_le_εMax := (mul_le_mul_of_nonneg_left hmax hC'₀.le).trans hc'₂
      isRegularData := hreg }
  -- the averages of `U_{h,1/2}` on the layers are the data `D_h`
  have hlay : S.ContainsLayerBlocks (ℓ.boxHalfSites P X) := hmin.containsLayerBlocks
  have hU₀avg : (Data.averages hr (U₀.extend 1)).EqOnLayers S (ℓ.boxHalfSites P X)
      (ℓ.boxHalfData P X V) :=
    (hlay.averages_extend_eqOnLayers hr Subset.rfl U₀ 1 (ℓ.boxHalfData P X V).background).trans
      ⟨fun j hj b hb h₁ h₂ ↦ by
        rw [Data.averages_apply_of_le hr _ hj]
        exact hX₁.isCritical.mem_constraintSet.2 j hj b hb h₁ h₂⟩
  obtain ⟨H, hH, w, hmove, horb⟩ := hcomp S hfit hS.eM₁_le (hS.boxHalfSupport hX)
    ((le_max_left _ _).trans heMc₀) hX₁ hX₂ (fun j b ↦ (hU.norm_le j b).trans hβρ)
    (hU.averages_eqOnLayers.trans (hU₀avg.symm.expMul hG B))
  obtain ⟨u, -, hu⟩ := DomainSeq.mem_orbit_detGauges_iff.1 horb
  refine ⟨⟨H, hH, GaugeTransform.coeHom u * w, ?_, ?_, ?_⟩, ?_⟩
  · -- on `Y_h ∩ W⁺` the continuations are not read
    refine Eq.trans (funext fun b ↦ ?_) (hu.trans ?_)
    · exact SupportField.extend_congr _ _ U (bondsIn_mono hU.boxHalfSites_subset b.2)
    · refine Eq.trans ?_ (GField.restrict_spacingMove_congr (V := U₀.extend 1)
        (fun b hb ↦ SupportField.extend_congr _ _ U₀ hb) hH _)
      rw [← GField.gauge_spacingMove, SupportField.restrict_gauge]
      rfl
  · intro j hj x hx hxi μ ν hμν
    refine hX.plaqDev_le_of_mem_oldLayer hTL (𝔫 := 𝔫) hBa₀ (hG := hG) ?_ _ hj hx hxi hμν
    rw [hU₀eq]
    exact (hK.minimiserHyp hfit (hS.boxHalfSupport hX)).axialMinimiser_mem_regularFields 𝔫.𝔱
      haS₀ haS₁ hV.1
  · intro j hj x hx hxi μ ν
    have hsc := hX.sc_boxHalfSeq_of_mem_oldLayer hTL (𝔫 := 𝔫) hj hx
    have hsize := hmove.size_le_of_rowDistGE (hX.rowDistGE_boxHalfSeq hTL hU.eq_zero hj hx)
      hU.norm_le
    rw [hsc] at hsize
    have hκ : 16 * Real.log T.L ≤ Q.δ₂ / 2 * (1 - (T.L : ℝ)⁻¹) *
        ((27 * T.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) := by
      rw [← div_le_iff₀' (by positivity)]
      exact (le_max_right _ _).trans heMc₀
    have hdecay := exp_neg_mul_le_oldLayerDecay T.L_pos hκ (P.oldOrder n) j
    -- the derivative at `x` reads the field at the bond from `x` in the direction `ν`
    have hb : (ν, x) ∈ bondsIn (ℓ.boxHalfSites P X) := by
      obtain ⟨κ, hκ⟩ := exists_ne ν
      obtain ⟨hxW, hc⟩ := Label.mem_oldInner.1 hxi
      obtain ⟨h₁, h₂, -⟩ := plaqCorners_subset_iff.1 (hc ν κ hκ.symm)
      refine mem_bondsIn.2 ⟨mem_inter.2 ⟨Label.oldNbhd_mono (by norm_num) hxW, h₁⟩,
        mem_inter.2 ⟨Label.oldNbhd_mono (by norm_num) (hX.mem_oldNbhd_succ_of_dinf_le_one hxW
          (dinf_le_one_of_mem_plaqCorners hκ.symm (mem_plaqCorners_self x ν κ) ?_)), h₂⟩⟩
      exact (plaqCorners_subset_iff.1 (Subset.refl (plaqCorners x ν κ))).2.1
    have hDfw : Dfw (T.spacing 0 : ℂ) (U₀.extend V.background).toConfig ν (H μ) x =
        Dfw (T.spacing 0 : ℂ) (U₀.extend 1).toConfig ν (H μ) x := by
      have h : (U₀.extend V.background).toConfig ν x = (U₀.extend 1).toConfig ν x :=
        congrArg _ (SupportField.extend_congr _ _ U₀ hb)
      simp only [Dfw, h]
    rw [hDfw]
    refine (mul_norm_add_sq_mul_norm_Dfw_le_comparisonFieldSize (U₀.extend 1) H
      (T.spacing_pos j).le x μ ν).trans (hsize.trans ?_)
    rw [show -(Q.δ₂ / 2 * (T.L * T.M * T.R (P.oldOrder n + 1) + (1 - (T.L : ℝ)⁻¹) *
        (((27 * T.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) * ((P.oldOrder n - j - 1 : ℕ) : ℝ)))) =
      -(Q.δ₂ / 2 * (T.L * T.M * T.R (P.oldOrder n + 1))) + -(Q.δ₂ / 2 * (1 - (T.L : ℝ)⁻¹) *
        ((27 * T.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) * ((P.oldOrder n - j - 1 : ℕ) : ℝ)) by ring,
      Real.exp_add]
    calc C * (Real.exp (-(Q.δ₂ / 2 * (T.L * T.M * T.R (P.oldOrder n + 1)))) *
          Real.exp (-(Q.δ₂ / 2 * (1 - (T.L : ℝ)⁻¹) *
            ((27 * T.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ) * ((P.oldOrder n - j - 1 : ℕ) : ℝ)))) * β
        ≤ C * (Real.exp (-(Q.δ₂ / 2 * (T.L * T.M * T.R (P.oldOrder n + 1)))) *
          oldLayerDecay T.L (P.oldOrder n) j) * β := by gcongr
      _ = _ := by ring
  · -- the bonds of layer zero near `W_h`: both fields are the data `V`
    intro μ x hx hx' hΩ hΩ'
    have hΩ₂ : x ∉ S.Ω 1 ∧ x + unit _ μ ∉ S.Ω 1 :=
      ⟨fun h ↦ hΩ (DomainSeq.localisedSeq_Ω_subset 1 h),
        fun h ↦ hΩ' (DomainSeq.localisedSeq_Ω_subset 1 h)⟩
    have hbl := DomainSeq.mem_layerBonds_zero_cast_iff.2 hΩ₂
    have hc : (T.cells 0 (Nat.zero_le _)).centre (x.cast T.cellNum_zero.symm) ∈
        ℓ.oldNbhd X (P.oldOrder n) 1 := (T.centre_cells_zero_cast x).symm ▸ hx
    have hD : (ℓ.boxHalfData P X V).background μ x = V.background μ x := by
      rw [Data.background_apply, Data.background_apply]
      exact Label.boxHalfData_of_mem (Nat.zero_le _) (Scales.mem_bondsMeeting.2 (.inl hc))
    refine (Label.extend_background_eq_of_eqOnLayers hU.subset_supportPlus U
      hU.averages_eqOnLayers hx hx' hΩ₂ ?_).trans
      (Label.extend_background_eq_of_eqOnLayers inter_subset_right U₀ hU₀avg hx hx' hΩ₂ hD).symm
    rw [Data.background_apply, Data.expMul_apply, hU.eq_zero 0 (Nat.zero_le _) _ hbl hc,
      LieSpace.expChart_zero, one_mul, ← Data.background_apply (ℓ.boxHalfData P X V), hD]

/-- **`lem:old-region-configuration`** (Core) without its last sentence: `eq:old-region-field` and
its consequence `eq:old-region-action`, at the same numbers, for numbers `Q` at which
`prop:comparison` holds at the block size and the width of `K`.  In the setting of
`exists_oldRegionField`, with `α = L² B₃ a_⋆` and `ω_o = C β e^{-½ δ₂ L M R_{h+1}}`, `δ₂` the rate
of `Q`, the configuration
`U` has the form of `eq:old-region-field` on `Y_h` (`Label.HasOldRegionForm`), and its weighted
actions in `W_h` differ from those of `U_{h,1/2}` by the bounds of `eq:old-region-action`
(`Label.HasOldRegionActionBounds`): for every weight, for the coupling function of the term and for
the weight `1`.

The last sentence of the lemma, that the configurations `c^{(m)}_X[U]` of the label have the
properties `Label.IsOldRegionConfig`, is
`HasSupportMovedMinimiser.exists_isOldRegionConfig_realLabelConfig`. -/
theorem IsMinimalOrbit.exists_oldRegionAction [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) {Q : ComparisonConstants}
    (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ (a ρ C : ℝ) (eMc₀ : ℕ), 0 < a ∧ a ≤ K.a₁v ∧ 2 * (K.B₃ * a) ≤ Q.a₀ ∧ 0 < ρ ∧ 0 ≤ C ∧
      ∀ ⦃T : CubeSystem⦄ ⦃n : ℕ⦄ ⦃ℓ : Label T n⦄ ⦃P : ROperationParams⦄
        ⦃X : Finset (T.pi n ℓ.ord_le).Idx⦄ ⦃𝔫 : StageNumbers T G⦄ ⦃eMc : ℕ⦄,
        eMc₀ ≤ eMc → 𝔫.MinimiserSetting K hr hG eMc → 28 ≤ T.L →
        ℓ.IsSmallOld P.toOperationParams X → P.aStar ≤ a →
        ∀ ⦃V : Data G T.toScales⦄, ℓ.IsBoxHalfRegular P X 𝔫 V →
        ∀ ⦃e : ℕ⦄ ⦃he : e ≤ T.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq T.toScales e he R⦄
          ⦃W₁ : Finset (Site T.size)⦄ ⦃V₁ : Data G T.toScales⦄ ⦃U : SupportField G W₁⦄
          ⦃B : (j : ℕ) → Fin 4 × Site (T.cellNum j) → LieSpace 𝔫.cubeTest.hG⦄ ⦃β : ℝ⦄,
          ℓ.IsOldRegionConfig P X 𝔫 V D V₁ Q.a₀ U B β → β ≤ ρ →
          ℓ.HasOldRegionForm P.toOperationParams X (U.extend V.background)
              ((ℓ.boxHalfMinimiser P X 𝔫 V).extend V.background) ((L : ℝ) ^ 2 * (K.B₃ * P.aStar))
              (C * β * Real.exp (-(Q.δ₂ / 2 * (L * T.M * T.R (P.oldOrder n + 1))))) ∧
            ℓ.HasOldRegionActionBounds P.toOperationParams X (U.extend V.background)
              ((ℓ.boxHalfMinimiser P X 𝔫 V).extend V.background) ((L : ℝ) ^ 2 * (K.B₃ * P.aStar))
              (C * β * Real.exp (-(Q.δ₂ / 2 * (L * T.M * T.R (P.oldOrder n + 1))))) := by
  obtain ⟨a, ρ, C, eMc₀, ha, ha₁, hBa, hNa, hρ, hC, hCρ, h⟩ := hK.exists_oldRegionField hQ
  refine ⟨a, ρ, C, eMc₀, ha, ha₁, hBa, hρ, hC, ?_⟩
  intro T n ℓ P X 𝔫 eMc heMc hS hTL hX haS V hV e he R _ D W₁ V₁ U B β hU hβ
  have hform := h heMc hS hTL hX haS hV hU hβ
  have hβ₀ : 0 ≤ β := (norm_nonneg _).trans (hU.norm_le 0 (0, 0))
  have hB₃ := K.B₃_pos
  have haS₀ := P.aStar_pos
  have hδ := Q.δ₂_pos
  refine ⟨hform, hform.hasOldRegionActionBounds hX (by positivity) (by positivity)
    (le_trans (by gcongr) hNa) ((mul_le_mul_of_nonneg_left ?_ zero_le_two).trans hCρ)⟩
  refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)).trans (by gcongr)
  exact neg_nonpos.2 (by positivity)

end MinimiserConstants

end WilsonLoop

end CoreLean
