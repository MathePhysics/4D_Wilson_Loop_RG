module

public import CoreLean.WalkLocality
public import CoreLean.GridClose2
public import CoreLean.GridClose3
public import CoreLean.GridMk
public import CoreLean.GridWalksIII

@[expose] public section

/-! # `lem:walk-locality` for the families of the walk sections

The conclusion `WalkLocalityConcl` for the families of the lemma, in a bundled setting built from two step settings
(`Built`: the radii of `WGrid.ofSetting`), under the hypotheses of the lemma: the block size `eq:block-size` and
`10M < L^{m_𝕋}` in both settings, `L ≥ 5`, `R_W ≥ 30`, `Ω_{n+2} = ∅`, the sets of bonds `S`, `S'` corresponding at the
bonds with both ends in `X` (`hS`, in the form of the sets of layer bonds which the families use), the bounds of the
earlier families from which a family is formed, in each setting, and their transports on `X₀` (the induction of the
proof of the lemma). The families whose transports hold for every family of local domains (the leaf families of
`thm:walks`, `lem:sup-walks`, `lem:local-units`, `thm:walk-structure`, `lem:block-walks`(i), …) give the conclusion
by `walkLocality_of` with their transports at `G.inn` and any pair of corresponding local domains (`Qw_corr`, …,
`QGamXT_corr`); the theorems below are those whose transports needed hypotheses which the lemma does not state.
* `WGrid.Built`, `WGrid.ofSetting_built`, `WGrid.hρd_inn`, `WGrid.walkLocality_biP`, `WGrid.walkLocality_ufwK`,
  `WGrid.walkLocality_uipK`, `WGrid.walkLocality_mwT`, `WGrid.walkLocality_sqrt`, `WGrid.walkLocality_log`,
  `WGrid.walkLocality_leaf`. -/

open scoped Matrix.Norms.L2Operator
open MeasureTheory Set

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages
  SequenceAverages

variable {N : ℕ} [NeZero N]

namespace WGrid

/-- **A bundled setting with the radii of `ofCorr`.** -/
def Built (G : WGrid) : Prop :=
  (∀ j, G.ρB j = mkρB G.S.L G.mw j G.e) ∧ (∀ j, G.Rd j = mkRd G.S.L G.mw j G.e)

/-- The bundled setting of two step settings is built. -/
lemma ofSetting_built (S S' : SeqDom) (n : ℕ) (hn : n < S.k) (hk : S'.k = S.k) (hL : S'.L = S.L) (mw : ℕ)
    (hmw : mw ≤ (oldSeq S n).mM) (hmw' : mw ≤ (oldSeq S' n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (hC' : RetainedBaseCells (oldSeq S' n) mw) (hR4 : 4 ≤ S.R) (hR4' : 4 ≤ S'.R)
    (hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM)
    (hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R)
    (hM' : 12 ≤ (walkSeq S' n mw hmw' hC').L ^ (walkSeq S' n mw hmw' hC').mM)
    (hR' : 12 * (walkSeq S' n mw hmw' hC').L ≤ (walkSeq S' n mw hmw' hC').R)
    {ΩD : Set (Tor (ellT S.L S.mT))} {ΩD' : Set (Tor (ellT S'.L S'.mT))} (hWd : S.IsWide ΩD) (hWd' : S'.IsWide ΩD')
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) (hD' : GridDirichlet (walkSeq S' n mw hmw' hC') hM' hR' ΩD')
    (X : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))))
    (τ : GridMap (walkSeq S n mw hmw hC) (walkSeq S' n mw hmw' hC') n X)
    (hO : ∀ x ∈ X, S.ef x ∈ S.Ω (n + 1)) (hO' : ∀ x ∈ X, S'.ef (τ.map x) ∈ S'.Ω (n + 1)) (e m' : ℕ)
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ (walkSeq S n mw hmw hC).mM) (heM' : e + 1 ≤ (walkSeq S' n mw hmw' hC').mM)
    (RW : ℕ) (hRW : 30 ≤ RW) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    (hT : 10 * S.L ^ S.mM < S.L ^ S.mT) (hsz' : (20 + 2 * RW) * S'.L * S'.L ^ mw ≤ S'.L ^ S'.mM)
    (hT' : 10 * S'.L ^ S'.mM < S'.L ^ S'.mT) (hL5 : 5 ≤ S.L) (hmw4 : 4 ≤ mw) :
    (ofSetting S S' n hn hk hL mw hmw hmw' hC hC' hR4 hR4' hM hR hM' hR' hWd hWd' hD hD' X τ hO hO' e m' hme heM heM' RW hRW hsz hT
      hsz' hT' hL5 hmw4).Built :=
  ⟨fun _ => rfl, fun _ => rfl⟩

variable (G : WGrid)

/-- `ρ_B ≥ R_d + 2M_wa_n` in the restriction to `X₀` of a built setting. -/
lemma hρd_inn (hB : G.Built) :
    ∀ j ≤ G.inn.n, (G.inn.Rd j : ℤ) + 2 * ((G.inn.S.L ^ (G.inn.mw + j) : ℕ) : ℤ) ≤ G.inn.ρB j :=
  hρd_of G.inn hB.1 hB.2

/-- **In the region `𝒪` every bond with its first end in `X` carries a bond of `𝖻(𝒪)`, and so does its image.** -/
lemma hbO_of_region (hO : G.InRegion) : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X),
    RetainedUnit.FromBO G.S' G.n (G.lbMap c hc) ↔ RetainedUnit.FromBO G.S G.n c := fun c hc => by
  have hsc := G.lbond_scale hO c hc
  obtain ⟨z, hz, hcz, hcz'⟩ := G.lbond_lbOf c hc hsc
  have hzX : upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X := by rw [hz]; exact hc
  have hzO : RetainedGauge.levelPoint G.S G.n z ∈ stepO G.S G.n :=
    (congrArg (fun p => p ∈ stepO G.S G.n) (levelPoint_eq_ef G.S G.n_le_kT z)).mpr
      ((congrArg (fun p => G.S.ef p ∈ stepO G.S G.n) hz).mpr (hO _ hc))
  have hb : (c.1.2.2, z) ∈ bO G.S G.n := Or.inl hzO
  have hb' : (G.τ.σ c.1.2.2, G.τn z) ∈ bO G.S' G.n := Or.inl ((G.stepO_corr hzX).2 hzO)
  exact iff_of_true
    ((fromBO_iff (S := G.S') (n := G.n) (c := G.lbMap c hc) (b := (G.τ.σ c.1.2.2, G.τn z)) hcz').2 hb')
    ((fromBO_iff (S := G.S) (n := G.n) (c := c) (b := (c.1.2.2, z)) hcz).2 hb)

/-- **The leaf families**: the conclusion of the lemma for any family carried on `X₀`, for corresponding families of
local domains. -/
theorem walkLocality_leaf {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁'] [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂']
    {T₁ : E₁ → E₁'} {T₂ : E₂ → E₂'} {RW : ℕ} (hsz : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM)
    (hT : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (hsz' : (20 + 2 * RW) * G.S'.L * G.S'.L ^ G.mw ≤ G.S'.L ^ G.S'.mM)
    (hT' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT) {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {𝔔' : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)} (h𝔔 : DomCorr 𝔔 𝔔') (h𝔔' : DomCorr 𝔔' 𝔔)
    {I I' : Type*} {ω : I → RWalk G.hD RW} {K : I → Quad G.T N → E₁ →L[ℂ] E₂} {ω' : I' → RWalk G.hD' RW}
    {K' : I' → Quad G.T' N → E₁' →L[ℂ] E₂'}
    (hF : FamTransport G.inn.τ G.inn.hk T₁ T₂ 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω K ω' K') :
    G.WalkLocalityConcl T₁ T₂ 𝔔 𝔔' ω K ω' K' :=
  G.walkLocality_of (G.hsm_of hsz hT) (G.hsm_of' hsz' hT') h𝔔 h𝔔' hF

/-- **`thm:walks`(iii) under the lemma** (an instance of `walkLocality_leaf`): the terms `G'_ω` of the walks of the
cubes of `𝒟`, for corresponding families of local domains. -/
theorem walkLocality_walksIII {RW : ℕ} (hsz : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM)
    (hT : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (hsz' : (20 + 2 * RW) * G.S'.L * G.S'.L ^ G.mw ≤ G.S'.L ^ G.S'.mM)
    (hT' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT) {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {𝔔' : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)} (h𝔔 : DomCorr 𝔔 𝔔') (h𝔔' : DomCorr 𝔔' 𝔔) :
    G.WalkLocalityConcl (fun f => G.inn.τ.transportL (N := N) G.inn.X f) (fun f => G.inn.τ.transportL (N := N) G.inn.X f)
      𝔔 𝔔' (G.inn.ωD RW)
      (fun j Φ => LinearMap.toContinuousLinearMap
        (WalksG.walkTerm (DeltaS G.T.toDomSeq Φ.U (SFBounds.Wf G.T Φ.U)) (hCDir (N := N) _ G.hM G.hR G.hD)
          (fun r => cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD r))
            (scalarCubeOp G.hM G.hR G.hme G.heM G.hD Φ.U r)) j.1.1 j.1.2))
      (G.inn.ωD' RW)
      (fun j Φ => LinearMap.toContinuousLinearMap
        (WalksG.walkTerm (DeltaS G.T'.toDomSeq Φ.U (SFBounds.Wf G.T' Φ.U)) (hCDir (N := N) _ G.hM' G.hR' G.hD')
          (fun r => cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' r))
            (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' Φ.U r)) j.1.1 j.1.2)) :=
  G.walkLocality_leaf hsz hT hsz' hT' h𝔔 h𝔔' (G.inn.famTransport_walksIII 𝔔 RW)

variable {GG : GaugeGroup N} (hG : GG.LieInput) {RW RX : ℕ} (hRXW : RX ≤ RW)

/-- **`lem:block-inverse-walks` under the lemma**: the family of `(Y + Σ𝒵)^{-1}` formed from a family `(𝒴_ι)` with the
bounds of the lemma in each setting and carried on `X₀`. -/
theorem walkLocality_biP (m : ℝ) (hsz : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM)
    (hT : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (hsz' : (20 + 2 * RW) * G.S'.L * G.S'.L ^ G.mw ≤ G.S'.L ^ G.S'.mM)
    (hT' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT) (hRX : 32 * G.T.L ≤ RX) {ccube cE : ℝ}
    (hRM : G.T.L ≤ G.T.R * G.T.L ^ G.T.mM) (hRM' : G.T'.L ≤ G.T'.R * G.T'.L ^ G.T'.mM) {B B' : ℝ} {p p' : ℤ}
    {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') {I I' : Type} {ωY : I → RWalk G.hD RW} {ωY' : I' → RWalk G.hD' RW}
    {b : I → ℝ} {b' : I' → ℝ}
    {KY : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {KY' : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    (hY : IsWalkFamily GG (dataKind G.T) (dataKind G.T) (Qu (hM := G.hM) (hR := G.hR) GG ccube) B p δ ωY b KY)
    (hY' : IsWalkFamily GG (dataKind G.T') (dataKind G.T') (Qu (hM := G.hM') (hR := G.hR') GG ccube) B' p' δ' ωY' b'
      KY')
    (hYt : FamTransport G.inn.τ G.inn.hk G.inn.transportD G.inn.transportD (QY (hM := G.hM) (hR := G.hR) GG ccube cE RX)
      (fun ω => ω.X) (fun ω => ω.X) ωY KY ωY' KY') :
    G.WalkLocalityConcl G.inn.transportD G.inn.transportD (QY (hM := G.hM) (hR := G.hR) GG ccube cE RX)
      (QY (hM := G.hM') (hR := G.hR') GG ccube cE RX) (biPW G.hD hRXW ωY) (biPK hG G.hD hRXW m KY ωY)
      (biPW G.hD' hRXW ωY') (biPK hG G.hD' hRXW m KY' ωY') :=
  G.walkLocality_leaf hsz hT hsz' hT'
    (QY_corr (hM := G.hM) (hR := G.hR) (hM' := G.hM') (hR' := G.hR') G.hL GG ccube cE RX)
    (QY_corr (hM := G.hM') (hR := G.hR') (hM' := G.hM) (hR' := G.hR) G.hL.symm GG ccube cE RX)
    (G.inn.famTransport_biPc hG hRXW m hsz hT hsz' hT' hRX hRM hRM' hδ hδ' hY hY' hYt)

/-- **`lem:unit-form-walks`(i) under the lemma**: the family `𝒦` formed from a family `(𝒴_ι)` with bounds in each
setting and carried on `X₀`, the step settings with `Ω_{n+2} = ∅`, `L ≥ 5`, the sets `S`, `S'` of the bonds of
`T^{(n)}` corresponding at the bonds with both ends in `X`, and the bonds of the layers which come from `𝖻(𝒪)` with their first end in `X` corresponding (`hbO`). -/
theorem walkLocality_ufwK_bO (γb : ℝ) (hL5 : 5 ≤ G.S.L) (hbO : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X),
      RetainedUnit.FromBO G.S' G.n (G.lbMap c hc) ↔ RetainedUnit.FromBO G.S G.n c) (hΩ : G.S.Ω (G.n + 2) = ∅)
    (hΩ' : G.S'.Ω (G.n + 2) = ∅)
    {Sb : Set (Fin 4 × Site (nn (hS G.S) G.S.mT G.S.k G.n))}
    {Sb' : Set (Fin 4 × Site (nn (hS G.S') G.S'.mT G.S'.k G.n))}
    (hS : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), bondEnd G.T c ∈ G.X →
      ((∃ b ∈ Sb, ((G.n, RetainedGauge.levelPoint G.S G.n b.2, b.1) : ℕ × Tor (ellT G.S.L G.S.mT) × Fin 4) = c.1) ↔
        ∃ b' ∈ Sb', ((G.n, RetainedGauge.levelPoint G.S' G.n b'.2, b'.1) : ℕ × Tor (ellT G.S'.L G.S'.mT) × Fin 4) =
          (G.lbMap c hc).1))
    (hsz : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM) (hT : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT)
    (hsz' : (20 + 2 * RW) * G.S'.L * G.S'.L ^ G.mw ≤ G.S'.L ^ G.S'.mM)
    (hT' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT) (hRX : 32 * G.T.L ≤ RX)
    {𝔔u 𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {𝔔u' 𝔔' : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)} (h𝔔 : ∀ q r, 𝔔 q r ⊆ 𝔔u q r)
    (h𝔔' : ∀ q r, 𝔔' q r ⊆ 𝔔u' q r) (hC : DomCorr 𝔔 𝔔') (hC' : DomCorr 𝔔' 𝔔)
    (hRM : G.T.L ≤ G.T.R * G.T.L ^ G.T.mM) (hRM' : G.T'.L ≤ G.T'.R * G.T'.L ^ G.T'.mM) {B B' : ℝ} {p p' : ℤ}
    {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') {I I' : Type} {ωY : I → RWalk G.hD RW} {ωY' : I' → RWalk G.hD' RW}
    {b : I → ℝ} {b' : I' → ℝ}
    {KY : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {KY' : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    (hY : IsWalkFamily GG (dataKind G.T) (dataKind G.T) 𝔔u B p δ ωY b KY)
    (hY' : IsWalkFamily GG (dataKind G.T') (dataKind G.T') 𝔔u' B' p' δ' ωY' b' KY')
    (hYt : FamTransport G.inn.τ G.inn.hk G.inn.transportD G.inn.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      ωY KY ωY' KY') :
    G.WalkLocalityConcl G.inn.transportD G.inn.transportD 𝔔 𝔔' (ufwW G.hD hRXW ωY) (ufwK hG G.hD hRXW γb ωY KY Sb)
      (ufwW G.hD' hRXW ωY') (ufwK hG G.hD' hRXW γb ωY' KY' Sb') :=
  G.walkLocality_leaf hsz hT hsz' hT' hC hC'
    (G.inn.famTransport_ufwKc hG hRXW γb (G.inn.hL5_of hL5) hΩ hΩ'
      (fun c hc => hS c (G.inner_sub hc) (G.end_mem hc)) (fun c hc => hbO c (G.inner_sub hc))
      hsz hT hsz' hT' hRX h𝔔 h𝔔' hC hRM hRM' hδ hδ' hY hY' hYt)

/-- **`lem:unit-form-walks`(i) under the lemma**: the family `𝒦` formed from a family `(𝒴_ι)` with bounds in each
setting and carried on `X₀`, the step settings with `Ω_{n+2} = ∅`, `L ≥ 5`, the sets `S`, `S'` of the bonds of
`T^{(n)}` corresponding at the bonds with both ends in `X`; in the region `𝒪` (`hbO_of_region`). -/
theorem walkLocality_ufwK (γb : ℝ) (hL5 : 5 ≤ G.S.L) (hO : G.InRegion) (hΩ : G.S.Ω (G.n + 2) = ∅)
    (hΩ' : G.S'.Ω (G.n + 2) = ∅)
    {Sb : Set (Fin 4 × Site (nn (hS G.S) G.S.mT G.S.k G.n))}
    {Sb' : Set (Fin 4 × Site (nn (hS G.S') G.S'.mT G.S'.k G.n))}
    (hS : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), bondEnd G.T c ∈ G.X →
      ((∃ b ∈ Sb, ((G.n, RetainedGauge.levelPoint G.S G.n b.2, b.1) : ℕ × Tor (ellT G.S.L G.S.mT) × Fin 4) = c.1) ↔
        ∃ b' ∈ Sb', ((G.n, RetainedGauge.levelPoint G.S' G.n b'.2, b'.1) : ℕ × Tor (ellT G.S'.L G.S'.mT) × Fin 4) =
          (G.lbMap c hc).1))
    (hsz : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM) (hT : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT)
    (hsz' : (20 + 2 * RW) * G.S'.L * G.S'.L ^ G.mw ≤ G.S'.L ^ G.S'.mM)
    (hT' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT) (hRX : 32 * G.T.L ≤ RX)
    {𝔔u 𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {𝔔u' 𝔔' : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)} (h𝔔 : ∀ q r, 𝔔 q r ⊆ 𝔔u q r)
    (h𝔔' : ∀ q r, 𝔔' q r ⊆ 𝔔u' q r) (hC : DomCorr 𝔔 𝔔') (hC' : DomCorr 𝔔' 𝔔)
    (hRM : G.T.L ≤ G.T.R * G.T.L ^ G.T.mM) (hRM' : G.T'.L ≤ G.T'.R * G.T'.L ^ G.T'.mM) {B B' : ℝ} {p p' : ℤ}
    {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') {I I' : Type} {ωY : I → RWalk G.hD RW} {ωY' : I' → RWalk G.hD' RW}
    {b : I → ℝ} {b' : I' → ℝ}
    {KY : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {KY' : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    (hY : IsWalkFamily GG (dataKind G.T) (dataKind G.T) 𝔔u B p δ ωY b KY)
    (hY' : IsWalkFamily GG (dataKind G.T') (dataKind G.T') 𝔔u' B' p' δ' ωY' b' KY')
    (hYt : FamTransport G.inn.τ G.inn.hk G.inn.transportD G.inn.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      ωY KY ωY' KY') :
    G.WalkLocalityConcl G.inn.transportD G.inn.transportD 𝔔 𝔔' (ufwW G.hD hRXW ωY) (ufwK hG G.hD hRXW γb ωY KY Sb)
      (ufwW G.hD' hRXW ωY') (ufwK hG G.hD' hRXW γb ωY' KY' Sb') :=
  G.walkLocality_leaf hsz hT hsz' hT' hC hC'
    (G.inn.famTransport_ufwKc hG hRXW γb (G.inn.hL5_of hL5) hΩ hΩ'
      (fun c hc => hS c (G.inner_sub hc) (G.end_mem hc)) (fun c hc => G.hbO_of_region hO c (G.inner_sub hc))
      hsz hT hsz' hT' hRX h𝔔 h𝔔' hC hRM hRM' hδ hδ' hY hY' hYt)

/-- **`lem:unit-inverse-walks` under the lemma**: the family of `(x + Γ_S)^{-1}` formed from a family `𝒦` with bounds
in each setting and carried on `X₀`, the sets of bonds `S`, `S'` corresponding at the bonds with both ends in `X`. -/
theorem walkLocality_uipK (hsz : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM)
    (hT : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (hsz' : (20 + 2 * RW) * G.S'.L * G.S'.L ^ G.mw ≤ G.S'.L ^ G.S'.mM)
    (hT' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT) {Sbs : Set (LBond G.T)} {Sbs' : Set (LBond G.T')}
    (hS : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), bondEnd G.T c ∈ G.X → (G.lbMap c hc ∈ Sbs' ↔ c ∈ Sbs))
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {𝔔₂ : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)} (hC : DomCorr 𝔔 𝔔₂) (hC' : DomCorr 𝔔₂ 𝔔)
    (hRM : G.T.L ≤ G.T.R * G.T.L ^ G.T.mM) (hRM' : G.T'.L ≤ G.T'.R * G.T'.L ^ G.T'.mM) {B B' : ℝ} {p p' : ℤ}
    {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') {I I' : Type} {ω : I → RWalk G.hD RW} {ω' : I' → RWalk G.hD' RW}
    {b : I → ℝ} {b' : I' → ℝ}
    {K : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {K' : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    (hK : IsWalkFamily GG (dataKind G.T) (dataKind G.T) 𝔔 B p δ ω b K)
    (hK' : IsWalkFamily GG (dataKind G.T') (dataKind G.T') 𝔔₂ B' p' δ' ω' b' K')
    (hKt : FamTransport G.inn.τ G.inn.hk G.inn.transportD G.inn.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω K ω' K')
    {KΓ : ℕ} (hKW : KΓ ≤ RW + 9) (x : ℝ) :
    G.WalkLocalityConcl G.inn.transportD G.inn.transportD 𝔔 𝔔₂ (uipW G.hD ω KΓ) (uipK hG G.hD 𝔔 K ω KΓ Sbs x)
      (uipW G.hD' ω' KΓ) (uipK hG G.hD' 𝔔₂ K' ω' KΓ Sbs' x) :=
  G.walkLocality_leaf hsz hT hsz' hT' hC hC'
    (G.inn.famTransport_uipKc hG hsz hT hsz' hT' (G.lbS_iff hS) hC hRM hRM' hδ hδ' hK hK' hKt hKW x)

/-- **`lem:minimiser-walks`(iii) under the lemma**, on `𝔔_X`, the family of `Y` having bounds in each setting on a
family which contains `𝔔_Y`. -/
theorem walkLocality_mwT (hB : G.Built) (hRW : 2 ≤ RW) (γb : ℝ) {ccube cE γ β : ℝ} (hγ : 0 < γ)
    (hsz : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM) (hT : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT)
    (hsz' : (20 + 2 * RW) * G.S'.L * G.S'.L ^ G.mw ≤ G.S'.L ^ G.S'.mM)
    (hT' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT) (hRX : 32 * G.T.L ≤ RX)
    {𝔔u : DomFamily (S := G.T) (hM := G.inn.hM) (hR := G.inn.hR) (N := N)}
    {𝔔u' : DomFamily (S := G.T') (hM := G.inn.hM') (hR := G.inn.hR') (N := N)}
    (h𝔔 : ∀ q r, QY (hM := G.inn.hM) (hR := G.inn.hR) (N := N) GG ccube cE RX q r ⊆ 𝔔u q r)
    (h𝔔' : ∀ q r, QY (hM := G.inn.hM') (hR := G.inn.hR') (N := N) GG ccube cE RX q r ⊆ 𝔔u' q r)
    (hRM : G.T.L ≤ G.T.R * G.T.L ^ G.T.mM) (hRM' : G.T'.L ≤ G.T'.R * G.T'.L ^ G.T'.mM) {B B' : ℝ} {p p' : ℤ}
    {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') {b : TripleIdx (walkZ G.inn.hD RW) (mwωGr G.inn.hD RW hRW) (walkZ G.inn.hD RW) → ℝ}
    {b' : TripleIdx (walkZ G.inn.hD' RW) (mwωGr G.inn.hD' RW hRW) (walkZ G.inn.hD' RW) → ℝ}
    (hY : IsWalkFamily GG (dataKind G.inn.T) (dataKind G.inn.T) 𝔔u B p δ (mwωYB G.inn.hD RW hRW) b
      (mwKYB G.inn.hme G.inn.heM G.inn.hD GG hG RW hRW))
    (hY' : IsWalkFamily GG (dataKind G.inn.T') (dataKind G.inn.T') 𝔔u' B' p' δ' (mwωYB G.inn.hD' RW hRW) b'
      (mwKYB G.inn.hme G.inn.heM' G.inn.hD' GG hG RW hRW)) :
    G.WalkLocalityConcl (G.inn.τ.transportSrc G.inn.X) G.inn.transportD
      (QXT (hM := G.inn.hM) (hR := G.inn.hR) (N := N) GG ccube cE RX γ β)
      (QXT (hM := G.inn.hM') (hR := G.inn.hR') (N := N) GG ccube cE RX γ β)
      (trip3W (mwωM G.inn.hD RW hRW hRXW) (walkZ G.inn.hD RW) (mwωW G.inn.hD RW hRW))
      (mwKT G.inn.hme G.inn.heM G.inn.hD GG hG RW hRW hRXW γb)
      (trip3W (mwωM G.inn.hD' RW hRW hRXW) (walkZ G.inn.hD' RW) (mwωW G.inn.hD' RW hRW))
      (mwKT G.inn.hme G.inn.heM' G.inn.hD' GG hG RW hRW hRXW γb) :=
  G.walkLocality_leaf hsz hT hsz' hT'
    (QXT_corr (hM := G.hM) (hR := G.hR) (hM' := G.hM') (hR' := G.hR') G.hL G.hk GG ccube cE RX γ β)
    (QXT_corr (hM := G.hM') (hR := G.hR') (hM' := G.hM) (hR' := G.hR) G.hL.symm G.hk.symm GG ccube cE RX γ β)
    (G.inn.famTransport_mwTc hG hRXW γb hRW hγ (G.hρd_inn hB) hsz hT hsz' hT' hRX h𝔔 h𝔔' hRM hRM' hδ hδ' hY hY')

/-- **`lem:square-root-walks` under the lemma**: the integrals of the family of `(x + Γ_S)^{-1}` (continuous in `x` on
`[0, γ_r]`) and of the family of `(1_S + sΓ)^{-1}` (continuous in `s` on `[0, 1/γ_r]`), restricted to `S`, formed from
families carried on `X₀`, the sets of bonds `S`, `S'` corresponding at the bonds with both ends in `X`, `γ_r > 0`, for
corresponding families of local domains. -/
theorem walkLocality_sqrt (hsz : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM)
    (hT : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (hsz' : (20 + 2 * RW) * G.S'.L * G.S'.L ^ G.mw ≤ G.S'.L ^ G.S'.mM)
    (hT' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT) {𝔔 : DomFamily (S := G.T) (hM := G.inn.hM) (hR := G.inn.hR) (N := N)}
    {𝔔' : DomFamily (S := G.T') (hM := G.inn.hM') (hR := G.inn.hR') (N := N)} (hC : DomCorr 𝔔 𝔔') (hC' : DomCorr 𝔔' 𝔔)
    {Sset : Set (LBond G.T)} {Sset' : Set (LBond G.T')}
    (hS : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), bondEnd G.T c ∈ G.X → (G.lbMap c hc ∈ Sset' ↔ c ∈ Sset))
    {γr : ℝ} (hγ : 0 < γr) {I I' J J' J₁ J₁' : Type} {ω : I → RWalk G.inn.hD RW} {ω₂ : I' → RWalk G.inn.hD' RW}
    {ν : J → RWalk G.inn.hD RW} {ν₂ : J' → RWalk G.inn.hD' RW} {ω₁ : J₁ → RWalk G.inn.hD RW}
    {ω₁' : J₁' → RWalk G.inn.hD' RW}
    {Γf : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {Γf₂ : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    {Γ'f : J → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {Γ'f₂ : J' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    {K₁ : ℝ → J₁ → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {K₁' : ℝ → J₁' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    (hΓ : FamTransport G.inn.τ G.inn.hk G.inn.transportD G.inn.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω Γf ω₂ Γf₂)
    (hΓ' : FamTransport G.inn.τ G.inn.hk G.inn.transportD G.inn.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ν Γ'f ν₂
      Γ'f₂)
    (h₁ : FamTransportP G.inn.τ G.inn.hk G.inn.transportD G.inn.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω₁ K₁ ω₁'
      K₁')
    (hc₁ : ∀ j Φ, ContinuousOn (fun x => K₁ x j Φ) (Icc 0 γr))
    (hc₁' : ∀ j Φ, ContinuousOn (fun x => K₁' x j Φ) (Icc 0 γr))
    (hc₂ : ∀ j Φ, ContinuousOn (fun s => lfK G.inn.hD Sset ω Γf ν Γ'f s j Φ) (Icc 0 (1 / γr)))
    (hc₂' : ∀ j Φ, ContinuousOn (fun s => lfK G.inn.hD' Sset' ω₂ Γf₂ ν₂ Γ'f₂ s j Φ) (Icc 0 (1 / γr))) :
    G.WalkLocalityConcl G.inn.transportD G.inn.transportD 𝔔 𝔔'
      (Sum.elim ω₁ (lfW G.inn.hD ω ν))
      (fun l Φ => (restrBonds Sset).comp ((Sum.elim (fun j Φ => ∫ x in Ioc 0 γr, ((sqWeight x : ℝ) : ℂ) • K₁ x j Φ)
        (fun j Φ => ∫ x in Ioc 0 (1 / γr), ((sqWeight x : ℝ) : ℂ) • lfK G.inn.hD Sset ω Γf ν Γ'f x j Φ) l Φ).comp
          (restrBonds Sset)))
      (Sum.elim ω₁' (lfW G.inn.hD' ω₂ ν₂))
      (fun l Φ => (restrBonds Sset').comp ((Sum.elim
        (fun j Φ => ∫ x in Ioc 0 γr, ((sqWeight x : ℝ) : ℂ) • K₁' x j Φ)
        (fun j Φ => ∫ x in Ioc 0 (1 / γr), ((sqWeight x : ℝ) : ℂ) • lfK G.inn.hD' Sset' ω₂ Γf₂ ν₂ Γ'f₂ x j Φ) l Φ).comp
          (restrBonds Sset'))) :=
  G.walkLocality_leaf hsz hT hsz' hT' hC hC'
    (G.inn.famTransport_sqrtc (G.lbS_iff hS) hγ hΓ hΓ' h₁ hc₁ hc₁' hc₂ hc₂')

/-- **`lem:logarithm-walks` under the lemma**: the integral over `x` of the family of `(x + Γ_S)^{-1}` (continuous on
`[0, γ_r]`) and the terms of `log Γ_S` at `1/γ_r`, restricted to `S`, formed from families carried on `X₀`, the sets of
bonds `S`, `S'` corresponding at the bonds with both ends in `X`, `γ_r > 0`, for corresponding families of local
domains. -/
theorem walkLocality_log (hsz : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM)
    (hT : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (hsz' : (20 + 2 * RW) * G.S'.L * G.S'.L ^ G.mw ≤ G.S'.L ^ G.S'.mM)
    (hT' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT) {𝔔 : DomFamily (S := G.T) (hM := G.inn.hM) (hR := G.inn.hR) (N := N)}
    {𝔔' : DomFamily (S := G.T') (hM := G.inn.hM') (hR := G.inn.hR') (N := N)} (hC : DomCorr 𝔔 𝔔') (hC' : DomCorr 𝔔' 𝔔)
    {Sset : Set (LBond G.T)} {Sset' : Set (LBond G.T')}
    (hS : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), bondEnd G.T c ∈ G.X → (G.lbMap c hc ∈ Sset' ↔ c ∈ Sset))
    {γr : ℝ} (hγ : 0 < γr) {I I' J J' J₁ J₁' : Type} {ω : I → RWalk G.inn.hD RW} {ω₂ : I' → RWalk G.inn.hD' RW}
    {ν : J → RWalk G.inn.hD RW} {ν₂ : J' → RWalk G.inn.hD' RW} {ω₁ : J₁ → RWalk G.inn.hD RW}
    {ω₁' : J₁' → RWalk G.inn.hD' RW}
    {Γf : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {Γf₂ : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    {Γ'f : J → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {Γ'f₂ : J' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    {K₁ : ℝ → J₁ → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {K₁' : ℝ → J₁' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    (hΓ : FamTransport G.inn.τ G.inn.hk G.inn.transportD G.inn.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω Γf ω₂ Γf₂)
    (hΓ' : FamTransport G.inn.τ G.inn.hk G.inn.transportD G.inn.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ν Γ'f ν₂
      Γ'f₂)
    (h₁ : FamTransportP G.inn.τ G.inn.hk G.inn.transportD G.inn.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω₁ K₁ ω₁'
      K₁')
    (hc₁ : ∀ j Φ, ContinuousOn (fun x => K₁ x j Φ) (Icc 0 γr))
    (hc₁' : ∀ j Φ, ContinuousOn (fun x => K₁' x j Φ) (Icc 0 γr)) :
    G.WalkLocalityConcl G.inn.transportD G.inn.transportD 𝔔 𝔔'
      (Sum.elim ω₁ (lgL G.inn.hD ω ν))
      (fun l Φ => (restrBonds Sset).comp ((Sum.elim (fun j Φ => -∫ x in Ioc 0 γr, K₁ x j Φ)
        (fun l Φ => -((((1 : ℝ) / lgE G.inn.hD ω ν l : ℝ) : ℂ) • lgT0 G.inn.hD Sset ω Γf ν Γ'f (1 / γr) l Φ)) l Φ).comp
          (restrBonds Sset)))
      (Sum.elim ω₁' (lgL G.inn.hD' ω₂ ν₂))
      (fun l Φ => (restrBonds Sset').comp ((Sum.elim (fun j Φ => -∫ x in Ioc 0 γr, K₁' x j Φ)
        (fun l Φ => -((((1 : ℝ) / lgE G.inn.hD' ω₂ ν₂ l : ℝ) : ℂ) •
          lgT0 G.inn.hD' Sset' ω₂ Γf₂ ν₂ Γ'f₂ (1 / γr) l Φ)) l Φ).comp (restrBonds Sset'))) :=
  G.walkLocality_leaf hsz hT hsz' hT' hC hC'
    (G.inn.famTransport_logc (G.lbS_iff hS) hγ hΓ hΓ' h₁ hc₁ hc₁')

end WGrid

end GridMaps
end CoreLean
