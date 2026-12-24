module

public import CoreLean.LAKCube13
public import CoreLean.BoxDivision1

@[expose] public section

/-! # The box functions of configurations which correspond under a grid map

BALABAN_CORE.tex, `lem:permuted-grid-maps`: the contribution of a term treated by its box is formed with the gauge of a cube, which
is built with an order of the directions; it is identified by the function `F^Z(C)` of the configuration (`boxF`,
`lem:box-function`(i)), which does not depend on the gauge. For configurations `C`, `C'` which correspond at the bonds of `Z`, a gauge
`v` in which `C` is small on `Z` with the data `B` is carried to a gauge `v'(τx) = v(x)` in which `C'` is small on `Z' = τ(Z)` with the
carried data `B'` (`layerData_push'`); so `F^{Z'}(C') = 𝖥̃'(B') = 𝖥̃(B) = F^Z(C)`, if `𝖥̃'(B') = 𝖥̃(B)` for the real data small on `Z`.
* `WGrid.smallInGauge_grid`, `WGrid.boxF_grid`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational RelativeAverage WalkLocal PairConcrete
  BlockFormDirichlet.LayerBump SequenceOperators StepCubes

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WGrid

variable (G : WGrid) {Gg : GaugeGroup N} {hG : Gg.LieInput}

/-- **A configuration which corresponds to one small on `Z` is small on `Z'`**: `C` being small on `Z` in the gauge `v` with the data
`B`, `C'` is small on `Z'` in the gauge `v'(τx) = v(x)` with the carried data. -/
theorem smallInGauge_grid {j : ℕ} (Q : PairSetting hG G.S) (hj : j ≤ G.S.k) (hj' : j ≤ G.S'.k) (hSmM : G.S'.mM = G.S.mM)
    (hmcS : Q.mc ≤ G.S'.mT) (Z : Set (Tor (ellT G.S.L G.S.mT))) (Z' : Set (Tor (ellT G.S'.L G.S'.mT)))
    (hW : G.T.ef ⁻¹' Z ⊆ G.X) (hWW : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    (hΩ : ∀ i, 1 ≤ i → i ≤ j → G.T'.ef ⁻¹' minimalDomain G.T' Q.P.m₁ Q.mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ j → G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc Z i ⊆ G.X)
    (hmM : j ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ j < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ j < SequenceAverages.N0 G.T')
    (hrad : ∀ i ≤ j, 2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc Z j hj Q.mc_le)) i 0 + 1) <
        SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc Z j hj Q.mc_le)) i 0 + 1) < SequenceAverages.N0 G.T')
    (hcol : SupportCollar (zoneT G.S Q Z j hj) ((zoneT G.S Q Z j hj).ef ⁻¹' Z))
    (hcol' : SupportCollar (zoneT G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj')
      ((zoneT G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj').ef ⁻¹' Z'))
    (hRM : 2 * (zoneT G.S Q Z j hj).L ≤ (zoneT G.S Q Z j hj).R * (zoneT G.S Q Z j hj).L ^ (zoneT G.S Q Z j hj).mM)
    (hRM' : 2 * (zoneT G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj').L ≤
      (zoneT G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj').R *
        (zoneT G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj').L ^ (zoneT G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj').mM)
    {rZ : ℝ}
    (C : Config N (SequenceAverages.N0 G.T)) (C' : Config N (SequenceAverages.N0 G.T'))
    (hC : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' Z) μ → C' (G.τ.σ μ) (G.τ.map x) = C μ x)
    {v : Site (SequenceAverages.N0 G.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {B₀ : LBond (zoneT G.S Q Z j hj) → Mat}
    (hs₀ : SmallInGauge Q Z j hj rZ C v B₀) :
    ∃ v', SmallInGauge (Q.transport G.S' G.hL hSmM hmcS) Z' j hj' rZ C' v'
      (G.rowMap (m₁ := Q.P.m₁) (mc := Q.mc) hj hj' Q.mc_le hmcS Z Z' hW hΩ hΩX hmM hsm hsm' B₀) := by
  -- the carried gauge
  obtain ⟨v', hv', hvm⟩ : ∃ v' : Site (SequenceAverages.N0 G.T') → (Matrix (Fin N) (Fin N) ℂ)ˣ,
      (∀ y, v' y ∈ Gg.carrier) ∧ ∀ x ∈ G.T.ef ⁻¹' Z, v' (G.τ.map x) = v x := by
    refine ⟨fun y => if h : ∃ x ∈ G.T.ef ⁻¹' Z, G.τ.map x = y then v h.choose else 1, fun y => ?_, fun x hx => ?_⟩
    · dsimp only
      split_ifs
      · exact hs₀.1 _
      · exact Gg.carrier.one_mem
    · have h : ∃ x₁ ∈ G.T.ef ⁻¹' Z, G.τ.map x₁ = G.τ.map x := ⟨x, hx, rfl⟩
      dsimp only
      rw [dite_eq_left h]
      exact congrArg v (G.τ.injOn (hW h.choose_spec.1) (hW hx) h.choose_spec.2)
  -- the gauge transforms correspond at the bonds of `Z`
  have hU : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' Z) μ →
      supportedConfigValue G.T' (G.T'.ef ⁻¹' Z') (restrictSupport G.T' (G.T'.ef ⁻¹' Z') (C'.gauge v')) (G.τ.σ μ) (G.τ.map x) =
        supportedConfigValue G.T (G.T.ef ⁻¹' Z) (restrictSupport G.T (G.T.ef ⁻¹' Z) (C.gauge v)) μ x := by
    intro μ x hx
    have hx' : G.τ.map x ∈ bondsOf (G.T'.ef ⁻¹' Z') (G.τ.σ μ) := hWW ▸ G.bondsOf_map hW hx
    unfold supportedConfigValue restrictSupport
    rw [dite_eq_left (show (G.τ.σ μ, G.τ.map x) ∈ supportBondSet G.T' (G.T'.ef ⁻¹' Z') from hx'),
      dite_eq_left (show (μ, x) ∈ supportBondSet G.T (G.T.ef ⁻¹' Z) from hx)]
    show v' (G.τ.map x) * C' (G.τ.σ μ) (G.τ.map x) * (v' (G.τ.map x + CoreLean.unit _ (G.τ.σ μ)))⁻¹ =
      v x * C μ x * (v (x + CoreLean.unit _ μ))⁻¹
    rw [← G.map_add_unit (hW hx.1) (hW hx.2), hvm x hx.1, hvm _ hx.2, hC μ x hx]
    rfl
  -- `C'` is small on `Z'` in the carried gauge, with the carried data
  refine ⟨v', hv', fun cb => G.rowMap_mem hj hj' Q.mc_le hmcS Z Z' hW hΩ hΩX hmM hsm hsm' B₀ (· ∈ Gg.lie) Gg.zero_mem_lie hs₀.2.1 cb,
    (G.norm_rowMap_le hj hj' Q.mc_le hmcS Z Z' hW hΩ hΩX hmM hsm hsm' B₀).trans_lt hs₀.2.2.1, fun cb' hcb' => ?_⟩
  have hcb₂ : cb' ∈ BlockFormDirichlet.retainedLayerBonds (minimalSeq G.T' Q.P.m₁ Q.mc Z' j hj' hmcS)
      ((minimalSeq G.T' Q.P.m₁ Q.mc Z' j hj' hmcS).ef '' (G.τ.map '' (G.T.ef ⁻¹' Z))) :=
    (congrArg (fun W' => cb' ∈ BlockFormDirichlet.retainedLayerBonds (minimalSeq G.T' Q.P.m₁ Q.mc Z' j hj' hmcS)
      ((minimalSeq G.T' Q.P.m₁ Q.mc Z' j hj' hmcS).ef '' W')) hWW).mpr hcb'
  obtain ⟨cb, hc, hend, rfl, hcR⟩ := G.rlb_preimage hj hj' Q.mc_le hmcS Z Z' hW hΩ hΩX hmM hsm hsm' cb' hcb₂
  have e1 := G.layerData_push' hj hj' Q.mc_le hmcS Z Z' hW hΩ hΩX hmM hsm hsm' hrad
    (restrictSupport G.T (G.T.ef ⁻¹' Z) (C.gauge v)) hWW (restrictSupport G.T' (G.T'.ef ⁻¹' Z') (C'.gauge v')) hU cb hc hend
  have e2 := supportSetting_restricted_data _ _ hcol hRM (C.gauge v) cb hcR
  have e3 := supportSetting_restricted_data _ _ hcol' hRM' (C'.gauge v') _ hcb'
  rw [G.rowMap_apply hj hj' Q.mc_le hmcS Z Z' hW hΩ hΩX hmM hsm hsm' B₀ cb hcR hc hend]
  exact e3.symm.trans (e1.trans (e2.trans (hs₀.2.2.2 cb hcR)))

/-- **The functions `F^Z` of corresponding configurations agree** (see the module documentation). -/
theorem boxF_grid {j : ℕ} (Q : PairSetting hG G.S) (hj : j ≤ G.S.k) (hj' : j ≤ G.S'.k) (hSmM : G.S'.mM = G.S.mM)
    (hmcS : Q.mc ≤ G.S'.mT) (Z : Set (Tor (ellT G.S.L G.S.mT))) (Z' : Set (Tor (ellT G.S'.L G.S'.mT)))
    (hW : G.T.ef ⁻¹' Z ⊆ G.X) (hWW : G.τ.map '' (G.T.ef ⁻¹' Z) = G.T'.ef ⁻¹' Z')
    (hΩ : ∀ i, 1 ≤ i → i ≤ j → G.T'.ef ⁻¹' minimalDomain G.T' Q.P.m₁ Q.mc Z' i =
      G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc Z i))
    (hΩX : ∀ i, 1 ≤ i → i ≤ j → G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc Z i ⊆ G.X)
    (hmM : j ≤ G.T.mM + G.n + 1) (hsm : 2 * G.S.L ^ j < SequenceAverages.N0 G.T)
    (hsm' : 2 * G.S.L ^ j < SequenceAverages.N0 G.T')
    (hrad : ∀ i ≤ j, 2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc Z j hj Q.mc_le)) i 0 + 1) <
        SequenceAverages.N0 G.T ∧
      2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc Z j hj Q.mc_le)) i 0 + 1) < SequenceAverages.N0 G.T')
    (hcol : SupportCollar (zoneT G.S Q Z j hj) ((zoneT G.S Q Z j hj).ef ⁻¹' Z))
    (hcol' : SupportCollar (zoneT G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj')
      ((zoneT G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj').ef ⁻¹' Z'))
    (hRM : 2 * (zoneT G.S Q Z j hj).L ≤ (zoneT G.S Q Z j hj).R * (zoneT G.S Q Z j hj).L ^ (zoneT G.S Q Z j hj).mM)
    (hRM' : 2 * (zoneT G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj').L ≤
      (zoneT G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj').R *
        (zoneT G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj').L ^ (zoneT G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj').mM)
    {rZ : ℝ} {Ft : (LBond (zoneT G.S Q Z j hj) → Gg.lieCSubmodule hG) → ℂ}
    {Ft' : (LBond (zoneT G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj') → Gg.lieCSubmodule hG) → ℂ}
    (hinv : InvReal Q Z j hj rZ Ft) (hinv' : InvReal (Q.transport G.S' G.hL hSmM hmcS) Z' j hj' rZ Ft')
    (hFt : ∀ y : LBond (zoneT G.S Q Z j hj) → Gg.lieCSubmodule hG, (∀ cb, (y cb : Mat) ∈ Gg.lie) →
      ‖dataL hG (zoneT G.S Q Z j hj) y‖ < rZ →
      zeroOff (minimalSeq G.T Q.P.m₁ Q.mc Z j hj Q.mc_le) (G.T.ef ⁻¹' Z) (dataL hG (zoneT G.S Q Z j hj) y) =
        dataL hG (zoneT G.S Q Z j hj) y →
      Ft' (projL hG (G.rowMap (m₁ := Q.P.m₁) (mc := Q.mc) hj hj' Q.mc_le hmcS Z Z' hW hΩ hΩX hmM hsm hsm'
        (dataL hG (zoneT G.S Q Z j hj) y))) = Ft y)
    (C : Config N (SequenceAverages.N0 G.T)) (C' : Config N (SequenceAverages.N0 G.T'))
    (hC : ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' Z) μ → C' (G.τ.σ μ) (G.τ.map x) = C μ x)
    (hex : ∃ v B, SmallInGauge Q Z j hj rZ C v B) :
    boxF (Q.transport G.S' G.hL hSmM hmcS) Z' j hj' rZ Ft' C' = boxF Q Z j hj rZ Ft C := by
  obtain ⟨v, B, hv, hBl, hBn, hBd⟩ := hex
  -- the data vanishing off the retained bonds of `Z`
  obtain ⟨B₀, hB₀z, hB₀l, hB₀n, hB₀p⟩ : ∃ B₀ : LBond (minimalSeq G.T Q.P.m₁ Q.mc Z j hj Q.mc_le) → Mat,
      zeroOff (minimalSeq G.T Q.P.m₁ Q.mc Z j hj Q.mc_le) (G.T.ef ⁻¹' Z) B₀ = B₀ ∧ (∀ cb, B₀ cb ∈ Gg.lie) ∧ ‖B₀‖ < rZ ∧
      ∀ cb ∈ BlockFormDirichlet.retainedLayerBonds (minimalSeq G.T Q.P.m₁ Q.mc Z j hj Q.mc_le)
        ((minimalSeq G.T Q.P.m₁ Q.mc Z j hj Q.mc_le).ef '' (G.T.ef ⁻¹' Z)), B₀ cb = B cb :=
    ⟨zeroOff _ _ B, zeroOff_zeroOff _ _ B, zeroOff_mem _ _ Gg.zero_mem_lie hBl, (norm_zeroOff_le _ _ B).trans_lt hBn,
      fun cb hcb => zeroOff_pos _ _ B hcb⟩
  have hs₀ : SmallInGauge Q Z j hj rZ C v B₀ := ⟨hv, hB₀l, hB₀n, fun cb hcb =>
    (hBd cb hcb).trans (congrArg (fun t : Mat => expU (Complex.I • t)) (hB₀p cb hcb).symm)⟩
  obtain ⟨v', hs'⟩ := G.smallInGauge_grid Q hj hj' hSmM hmcS Z Z' hW hWW hΩ hΩX hmM hsm hsm' hrad hcol hcol' hRM hRM' C C' hC hs₀
  have hy : dataL hG (zoneT G.S Q Z j hj) (liftLie hG B₀ hB₀l) = B₀ := rfl
  have key := hFt (liftLie hG B₀ hB₀l) hB₀l (by rw [hy]; exact hB₀n) (by rw [hy]; exact hB₀z)
  rw [hy] at key
  refine (boxF_eq hinv' hs').trans (Eq.trans (congrArg Ft' ?_) (key.trans (boxF_eq hinv hs₀).symm))
  funext cb
  exact Subtype.ext (congrFun (dataL_projL_of_mem hG (zoneT G.S' (Q.transport G.S' G.hL hSmM hmcS) Z' j hj') _
    fun cb => Gg.lie_subset_lieC (hs'.2.1 cb)) cb).symm

end WGrid
end GridMaps
end CoreLean

end
