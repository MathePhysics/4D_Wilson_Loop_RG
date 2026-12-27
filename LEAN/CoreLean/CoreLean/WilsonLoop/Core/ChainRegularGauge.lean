module

public import CoreLean.WilsonLoop.Core.GaugeOfBoxes
public import CoreLean.WilsonLoop.Core.ThirdLinkBase

/-!
# The hypotheses of the chain in the gauge of the boxes

`prop:chain-regular` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) proves the hypotheses
(H1)–(H3) of the identities of the chain at the fields of a term "in the gauge of
`def:box-fluctuation`(iv)", that is, at the data `V''^v`, `𝖵^{(0)v}` with the gauge transformation
`v` of `exists_gauge_boxes`, which is trivial off the boxes `Λ_𝒳` and on `𝒲₁`.  This file reduces
them, and the hypotheses of `lem:third-link-identity`, to what depends on the gauge.

* The hypotheses on `U_n`, on `U_{n,Λ}`, and on `B_1` in `𝒴` do not see `v`
  (`Label.RChoice.ChainInvariantHyp`): they hold at `V''^v` if and only if they hold at `V''`.
* The regularity of `𝖵^c` and `U_{1,2} ∈ 𝔘(α₀)` depend on the gauge
  (`Label.RChoice.ChainCutHyp`), and so does the bound `α₁` of `lem:third-link-identity`.  They are
  hypotheses here, at the transformed data.

## Main statements

* `CoreLean.WilsonLoop.Label.RChoice.chainInvariantHyp_gauge_iff`: the invariance of the first part.
* `CoreLean.WilsonLoop.Label.RChoice.ThirdLinkHyp.gauge`: the hypotheses of
  `lem:third-link-identity` at the transformed data, from the bound `α₁` there.

## Implementation notes

* **Why `𝖵^c` depends on the gauge.**  Below the scale `n` it is `V''` on the bonds with an end in
  `𝒲₁`, and `1` on the other bonds with an end in `𝒵''`.  The transformation is `1` on `𝒲₁` and not
  next to it, so that the bonds which cross `∂𝒲₁` change and their neighbours do not: `𝖵^c` for
  `V''^v` is not in general a gauge transform of `𝖵^c` for `V''` (an observation, not proved here).
  In `𝒴`, which is away from `𝒲₁`, it does not change
  (`AreSmallOld.chainCutData_gauge_of_mem_bondsWithin`).

## References

* Core, `prop:chain-regular`, (H1)–(H3), `def:chain-members`, `def:box-fluctuation`(iv),
  `lem:third-link-identity`, `prop:chain-real`, `lem:problem-covariance`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The data of the cut sequence in `𝒴` -/

/-- **In `𝒴` the data `𝖵^c` do not see a gauge transformation which is trivial off the boxes**
(Core, `def:chain-members`(i) and the remark after it), on the bonds of the layers of the outer part
of the cut sequence: such a bond which carries `V''` has no end in a box
(`AreSmallOld.notMem_bondsMeeting_treatedBoxRegion_of_chainOuterSeq`). -/
theorem AreSmallOld.chainCutData_gauge_of_mem_bondsWithin
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
    {eMc M₁ : ℕ} (hM₁ : M₁ ≤ C.L ^ eMc) (heMc : eMc + 2 ≤ C.eM) {v : Site C.size → G.carrier}
    (hv : ∀ x ∉ ℓ.treatedBoxRegion P 𝒳, v x = 1) (V W₀ : Data G C.toScales) {j : ℕ} (hj : j ≤ C.k)
    {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ (h𝒳.chainOuterSeq hL M₁ hM₁ heMc).layerBonds j hj)
    (hY : b ∈ C.bondsWithin j hj (ℓ.chainOuterRegion P 𝒳)) :
    ℓ.chainCutData P 𝒳 (V.gauge v) W₀ j b.1 b.2 = ℓ.chainCutData P 𝒳 V W₀ j b.1 b.2 := by
  by_cases hB : b ∈ ℓ.chainBoxBonds P 𝒳 j hj
  · rw [chainCutData, chainCutData, Data.piecewise_apply_of_mem hj hB,
      Data.piecewise_apply_of_mem hj hB]
  by_cases hT : b ∈ ℓ.chainCutTrivialBonds P 𝒳 j hj
  · rw [chainCutData_of_mem_chainCutTrivialBonds hj hT,
      chainCutData_of_mem_chainCutTrivialBonds hj hT]
  rw [chainCutData_of_notMem_of_notMem hj hB hT, chainCutData_of_notMem_of_notMem hj hB hT]
  exact V.gauge_apply_of_notMem_bondsMeeting hv
    (h𝒳.notMem_bondsMeeting_treatedBoxRegion_of_chainOuterSeq hM₁ heMc hb hY hB hT)

variable [CompactSpace G.carrier] [NeZero N] {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}

/-! ### The hypotheses which do not see the gauge -/

namespace RChoice

variable {ρ : ℓ.RChoice}

variable {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
  {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ α₁' : ℝ} {V W₀ V₀ : Data G C.toScales}
  {VΛ Vn : GField G (C.cellNum n)}

/-- One direction of `chainInvariantHyp_gauge_iff`. -/
theorem ChainInvariantHyp.gauge (H : ChainInvariantHyp hρ 𝔟 hL K' Kd ε₁ V W₀ VΛ Vn)
    (v : Site C.size → G.carrier) (hv : ∀ x ∉ ℓ.treatedBoxRegion P ρ.treated, v x = 1) :
    ChainInvariantHyp hρ 𝔟 hL K' Kd ε₁ (V.gauge v) W₀ VΛ Vn := by
  have hRM := C.two_mul_L_le_mul_pow_eM
  have hcol := hρ.hasCollar_chainNewSupport hL
  have hbox := hρ.chainBoxField_gauge 𝔟 hL hv V VΛ
  have hcut {j : ℕ} {hj : j ≤ C.k} {b : Fin 4 × Site (C.cellNum j)}
      (hb : b ∈ outerSeq[hρ, hL, 𝔟].layerBonds j hj)
      (hY : b ∈ C.bondsWithin j hj (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus)) :=
    hρ.chainCutData_gauge_of_mem_bondsWithin hL 𝔟.M₁_le 𝔟.eMc_add_two_le hv V W₀ hj hb
      (Scales.bondsWithin_mono inter_subset_left hY)
  exact {
    newField_eq := fun b hb hbΛ ↦
      (H.newField_eq b hb hbΛ).trans (V.gauge_apply_of_notMem_bondsMeeting hv hbΛ).symm
    isOfMinimiser := H.isOfMinimiser
    ε₁_pos := H.ε₁_pos
    ε₁_le := H.ε₁_le
    isRegularData_box := ((hρ.eqOnProblem_chainBoxData_gauge hL hv V VΛ).isRegularData_iff hRM
      hcol).2 H.isRegularData_box
    isRegularData_new := ((eqOnLayers_newData_gauge hρ hL (fun x hx ↦ hv x fun h ↦ hx
      (hρ.treatedBoxRegion_subset_treatedRegion h)) _ V Vn).isRegularData_iff hRM hcol).2
        H.isRegularData_new
    isRegularData_outer := by
      rw [hbox]
      exact H.isRegularData_outer
    bondDeviation_box_lt_one := H.bondDeviation_box_lt_one
    norm_boxField_le := H.norm_boxField_le
    bondDeviation_outer_lt_one_of_mem_bondsWithin := fun j hj b hb hY ↦ by
      rw [hbox, bondDeviation_congr (hcut hb hY) rfl]
      exact H.bondDeviation_outer_lt_one_of_mem_bondsWithin j hj b hb hY
    norm_outerField_le_of_mem_bondsWithin := fun j hj b hb hY ↦ by
      rw [hbox, bondLog_congr (hcut hb hY) rfl]
      exact H.norm_outerField_le_of_mem_bondsWithin j hj b hb hY }

/-- **The hypotheses on `U_n`, `U_{n,Λ}` and `B_1` do not see a gauge transformation of the data of
the term which is trivial off the boxes** (Core, `prop:chain-regular`, the proof: "we may take the
fields in the gauge of `def:box-fluctuation`(iv)"). -/
theorem chainInvariantHyp_gauge_iff {v : Site C.size → G.carrier}
    (hv : ∀ x ∉ ℓ.treatedBoxRegion P ρ.treated, v x = 1) :
    ChainInvariantHyp hρ 𝔟 hL K' Kd ε₁ (V.gauge v) W₀ VΛ Vn ↔
      ChainInvariantHyp hρ 𝔟 hL K' Kd ε₁ V W₀ VΛ Vn := by
  refine ⟨fun H ↦ ?_, fun H ↦ H.gauge v hv⟩
  have h := H.gauge v⁻¹ fun x hx ↦ by rw [Pi.inv_apply, hv x hx, inv_one]
  rwa [Data.gauge_gauge, inv_mul_cancel, Data.gauge_one] at h

/-! ### The third link -/

/-- **The hypotheses of `lem:third-link-identity` at the transformed data** (Core,
`prop:chain-regular`, `lem:third-link-identity`), for every gauge transformation `v`: all but the
bound `α₁` hold at `V''^v`, `𝖵^{(0)v}` if they hold at `V''`, `𝖵^{(0)}`, the background
`U^{(0)}_n` being transformed (`backgroundField_gauge`).  The bound at the fields of the term is not
used, so that `α₁'` is any number for which it holds. -/
theorem ThirdLinkHyp.gauge (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁' V W₀ V₀) {B₃ : ℝ}
    (HU : ℓ.toDomainSeq.MinimiserUniquenessHyp 𝔟.hr ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (hε₁ : ε₁ ≤ 𝔟.a₁v) (v : Site C.size → G.carrier)
    (hα₁ : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
      b ∈ C.bondsWithin i hi ℓ.supportPlus →
        ‖(((V₀.gauge v i b.1 b.2 * (Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL (V.gauge v) W₀)
          i b.1 b.2)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ α₁) :
    ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ (V.gauge v) W₀ (V₀.gauge v) where
  data_eq i hi b hb hb' hbW := Data.gauge_apply_congr hi (H₀.data_eq i hi b hb hb' hbW) rfl rfl
  isRegularData := (isRegularData_gauge_iff _ _ _ _ _ _).2 H₀.isRegularData
  background_mem := by
    have h := congrArg (SupportField.restrict ℓ.supportPlus)
      (backgroundField_gauge (𝔱 := 𝔟.𝔱) HU (H₀.isRegularData.mono hε₁) v)
    rw [backgroundField_eq, backgroundField_eq, ← SupportField.extend_gauge,
      SupportField.restrict_extend, SupportField.restrict_extend] at h
    rw [h]
    exact gauge_mem_regularFields H₀.background_mem _
  norm_sub_one_le := hα₁

end RChoice

end CoreLean.WilsonLoop.Label
