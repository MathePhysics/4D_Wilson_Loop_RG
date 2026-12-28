module

public import CoreLean.WilsonLoop.Core.ChainSecondBoundary
public import CoreLean.WilsonLoop.Core.MoveOfBase

/-!
# The frame of the first configuration is a regular pair over the reference field

`lem:first-frame-admissible` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) is about the
argument `𝐔 = e^{ia₀𝔄}W₀` and the frame `(W₃, 𝕁_{W₃})`, `W₃ = e^{ia₀𝔶₃}W₀`, of the first
configuration of the chain, on the domain `Y₃`, in the units of the new sequence.  Its parts (i) and
(ii) are proved here, from the statements on a move of a base in `Core/MoveOfBase.lean`.  Its part
(iii) is `lem:argument-admissible` for the forms of these two parts.

## Main statements

* `Label.AreSmallOld.IsFirstConfig.current_frame`: `lem:first-frame-admissible`(i).
* `Label.AreSmallOld.IsFirstArgument.movedForm_isMove`: `lem:first-frame-admissible`(ii).
* `Label.AreSmallOld.IsFirstConfig.pairEntry_eq_current` identifies the pair of the frame with
  `(c₃, J(c₃))`.

## References

* Core `lem:first-frame-admissible`, `def:chain-pair`, `def:chain-base`, `def:chain-entries`,
  `eq:first-entry`, `prop:first-configuration`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

namespace Label.AreSmallOld

open AverageHolo Blocks CubeGrid SequenceIndex Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y : Finset (C.pi n ℓ.ord_le).Idx} {Zr : MinimiserCentre G C.toScales}
  {Z : ℓ.ChainCentre G} {Wp : Finset (Site C.size)} {Cfl Cl e t τ₀ : ℝ} {B : FlowBase N C.toScales}
  {𝔄 y₃ : Form1 N C.size} {A : ℓ.ChainArguments N}
  {k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- The setting of the new sequence and the domain `Y₃`, the union of the cubes of `Y`. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)

/-- The reference field on the bonds of `Y₃^∼`, continued by `1`. -/
local notation "U₃" => GField.toConfig (SupportField.extend 1
  (SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)))

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The sites within the unit of a site of `Y₃⁻` lie in `Y₃`** (Core, the proof of
`lem:first-frame-admissible`), `Y₃⁻` the union of the cubes of `Y₃` which touch no cube outside. -/
theorem mem_unionSites_of_d1_le (𝔟 : BoundaryParams C G) {x x' : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y))
    (hd : d1 x x' ≤ C.L ^ (h𝒳.chainNewSeq hL).toDomSeq.sc x) :
    x' ∈ (C.pi n ℓ.ord_le).unionSites Y :=
  CubeGrid.enlargeSites_unionSites_subset_iff.2 Subset.rfl
    ((h𝒳.firstSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y))).mem_X_of_d1_le hx hd)

/-- **The current of the frame of the first configuration** (Core `lem:first-frame-admissible`(i)),
with the numbers `c₂₆ = (512 L²√N)⁻¹` and `C₂₆ = 5125N` of `lem:two-moves`.  Let the reference field
have the constant `t` and the base over it the constant `τ₀`, and let `𝔶₃` be the field of the first
configuration (`prop:first-configuration`).  Let `F₀` be forms `K₀`, `ψ₀`, `p₀` over `U` of the
current `J(W₀)` of the base at the interior bonds of `Y₃`, with five numbers of at most `γ₀` on
`Y₃⁻` in the units of the new sequence, let `N(𝔶₃; x) ≤ ν₃` and `[𝔶₃]_β(x) ≤ ν₃` at the sites of
`Y₃⁻`, and let `t + τ₀ + ν₃ ≤ c₂₆`.  Then `J(W₃) = D^*_U(K₀ + K₃) + D_U ψ₀ + p₀ + p₃` at the
interior bonds of `Y₃`, with `K₃ = D_{W₀}𝔶₃`, and the five numbers of these forms on `Y₃⁻` are at
most `γ₀ + C₂₆ν₃`.

As in `LocalisedSetting.two_moves_bounds`, `G ⊆ G^c` is a hypothesis
(`GaugeGroup.carrier_le_complexified` for connected `G`).  These forms are over the reference field.
Those with respect to the configuration of the frame come from them by `SecondEntryForms.withConfig`
(`IsFirstConfig.pairEntry_eq_current`). -/
theorem IsFirstConfig.current_frame (hGc : G.carrier ≤ G.complexified)
    (hU : IsReferenceField 𝔖₃ 𝔫.cubeTest.hG t (SupportField.restrict (𝔖₃).X Z.base))
    (hB : (𝔖₃).IsFlowBase 𝔫.cubeTest.hG ν (SupportField.restrict _ Z.base) Zr τ₀ B)
    (hF : h𝒳.IsFirstConfig hL 𝔫 ν Y Z Wp Cfl Cl e B 𝔄 A y₃ k₃)
    (ht : 0 ≤ t) {β γ₀ ν₃ : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (h26 : 512 * (C.L : ℝ) ^ 2 * Real.sqrt N * (t + τ₀ + ν₃) ≤ 1)
    {F₀ : SecondEntryForms N C.size}
    (hF₀ : F₀.IsFormOf G (C.spacing 0 : ℂ) U₃ ((C.pi n ℓ.ord_le).unionSites Y)
      fun b ↦ current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG B.config b.1.1 b.1.2)
    (hs₀ : F₀.IsOfUnitSizeOn (h𝒳.chainNewSeq hL) U₃
      ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y)) β γ₀)
    (hy : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y),
      unitNorm U₃ y₃ ((h𝒳.chainNewSeq hL).spacingAt x) x ≤ ν₃)
    (hh : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y),
      (𝔖₃).unitHolder β U₃ y₃ x ≤ ν₃) :
    (F₀ + .ofMove (C.spacing 0 : ℂ) 𝔫.cubeTest.hG U₃ B.config y₃).IsFormOf G (C.spacing 0 : ℂ) U₃
        ((C.pi n ℓ.ord_le).unionSites Y) (fun b ↦ current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG
          (expMul (C.spacing 0 : ℂ) y₃ B.config) b.1.1 b.1.2) ∧
      (F₀ + .ofMove (C.spacing 0 : ℂ) 𝔫.cubeTest.hG U₃ B.config y₃).IsOfUnitSizeOn
        (h𝒳.chainNewSeq hL) U₃ ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y)) β
          (γ₀ + 5125 * N * ν₃) := by
  have hY₃ := (𝔖₃).Y_subset_X
  have hsub : (C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y) ⊆ (C.pi n ℓ.ord_le).unionSites Y :=
    CubeGrid.unionSites_mono (Cubes.shrink_subset 1 Y)
  have hRM : C.L ≤ 27 * C.L ^ C.eM := by
    have h := Nat.le_self_pow (n := C.eM)
      (by have := 𝔫.toBoundaryParams.eMc_add_two_le; omega) C.L
    omega
  exact ⟨hB.isBaseRep.isFormOf_add_ofMove hGc hY₃
      (fun b hb ↦ hF.form_mem b (bondsIn_mono hY₃ hb)) hF₀,
    hB.isBaseRep.isOfUnitSizeOn_add_ofMove hGc hRM ht hU.mem_regularFields hβ₀ hβ₁ h26
      (fun x hx x' hd ↦ mem_unionSites_of_d1_le (h𝒳 := h𝒳) (hL := hL)
        𝔫.toBoundaryParams hx hd) hy hh
      (fun b hb ↦ hF.form_mem b (bondsIn_mono (hsub.trans hY₃) hb)) hs₀⟩

/-- **The argument and the frame of the first configuration over the reference field** (Core
`lem:first-frame-admissible`(ii)): if `N(𝔄; x) ≤ s_⋆` and `N(𝔶₃; x) ≤ s_⋆` at the sites `x` of `Y₃`,
in the units of the new sequence, and `s_⋆ + τ₀ ≤ 1/16`, then `𝐔 = e^{ia₀A'}U` and
`W₃ = e^{ia₀A'₃}U` on the bonds which begin in `Y₃`, for `A' = a₀⁻¹Ψ(a₀𝔄, a₀𝐒₀)` and
`A'₃ = a₀⁻¹Ψ(a₀𝔶₃, a₀𝐒₀)` with values in `𝔤^c`, and `N(A'; x), N(A'₃; x) ≤ 5 (s_⋆ + τ₀)`; the Core
has the constant `16`. -/
theorem IsFirstArgument.movedForm_isMove {r : ℝ} {hr : G.IsLogRadius r}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    {s₀ c₉ B₈ ρ B₆ C₃ ε ϑ₁ sₛ : ℝ} {A' : Form1 N C.size}
    (hA : h𝒳.IsFirstArgument hL 𝔫 R s₀ ν Y z Zr Z hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A' A)
    (hF : h𝒳.IsFirstConfig hL 𝔫 ν Y Z Wp Cfl Cl e B 𝔄 A y₃ k₃) (hs : sₛ + τ₀ ≤ 1 / 16)
    (h𝔄 : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y,
      unitNorm U₃ 𝔄 ((h𝒳.chainNewSeq hL).spacingAt x) x ≤ sₛ)
    (hy : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y,
      unitNorm U₃ y₃ ((h𝒳.chainNewSeq hL).spacingAt x) x ≤ sₛ)
    {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y) :
    ((∀ μ, A.config μ x =
        expMul (C.spacing 0 : ℂ) (movedForm (C.spacing 0) 𝔄 B.form) U₃ μ x) ∧
      (∀ μ, movedForm (C.spacing 0) 𝔄 B.form μ x ∈ G.lieC) ∧
      unitNorm U₃ (movedForm (C.spacing 0) 𝔄 B.form) ((h𝒳.chainNewSeq hL).spacingAt x) x ≤
        5 * (sₛ + τ₀)) ∧
    (∀ μ, expMul (C.spacing 0 : ℂ) y₃ B.config μ x =
        expMul (C.spacing 0 : ℂ) (movedForm (C.spacing 0) y₃ B.form) U₃ μ x) ∧
      (∀ μ, movedForm (C.spacing 0) y₃ B.form μ x ∈ G.lieC) ∧
      unitNorm U₃ (movedForm (C.spacing 0) y₃ B.form) ((h𝒳.chainNewSeq hL).spacingAt x) x ≤
        5 * (sₛ + τ₀) := by
  rw [hA.config_eq]
  exact ⟨hA.isFlowBase.isBaseRep.movedForm_isMove hs hA.fluctuation_mem h𝔄 hx,
    hA.isFlowBase.isBaseRep.movedForm_isMove hs hF.form_mem hy hx⟩

/-- **The pair of the frame of the first configuration is `(c₃, J(c₃))`** (Core `eq:first-entry`),
at the interior bonds of `Y₃`: the frame has the configuration `W₃ = e^{ia₀𝔶₃}W₀` and the
transformation `k₃`, and the forms `K`, `ψ`, `p''` of `J(W₃)` with respect to `W₃`, which come from
any forms `F`, such as those of `IsFirstConfig.current_frame`. -/
theorem IsFirstConfig.pairEntry_eq_current
    (hF : h𝒳.IsFirstConfig hL 𝔫 ν Y Z Wp Cfl Cl e B 𝔄 A y₃ k₃)
    (F : SecondEntryForms N C.size) {b : Fin 4 × Site C.size}
    (hb : b ∈ innerBondsIn ((C.pi n ℓ.ord_le).unionSites Y)) :
    (B.pairFrame y₃ k₃ (F.withConfig (C.spacing 0 : ℂ) (expMul (C.spacing 0 : ℂ) y₃ B.config)
      ((C.pi n ℓ.ord_le).unionSites Y) fun b ↦ current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG
        (expMul (C.spacing 0 : ℂ) y₃ B.config) b.1.1 b.1.2)).pairEntry (C.spacing 0 : ℂ) b.1 b.2 =
      current (C.spacing 0 : ℂ) 𝔫.cubeTest.hG (h𝒳.firstConfig 𝔫.toBoundaryParams hL Wp
        ((C.pi n ℓ.ord_le).unionSites Y) Z A) b.1 b.2 :=
  B.pairEntry_pairFrame_eq_current 𝔫.cubeTest.hG F hF.gauge_mem hF.eq_gauge hb

end Label.AreSmallOld

end CoreLean.WilsonLoop
